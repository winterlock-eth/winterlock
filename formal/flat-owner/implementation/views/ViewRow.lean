import FlatV.ViewRead
import FlatV.LiveRowAt
import FlatV.DigestMemory

/-! `rowAt(row)`: the decoder (entry 94), `rowAt` (100) and the `Row`
encoder (101 with its tail 179). The encoder writes the nine words of the
ABI encoding at the free pointer and leaves the free pointer there. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def rowSelector : Nat := 0x49dd8510

/-- The nine words of `abi.encode(Row)`: the key (profile, material, scope,
start, height, rights), then stamp, era and epoch. -/
def rowWords (r : RowData) : List Nat :=
  [r.id, r.material, r.scope, r.start, r.height, r.rights, r.stamp, r.era, r.epoch]

def abiRow (r : RowData) : Bytes := toU8 ((rowWords r).flatMap (be 32))

/-- The field widths of the ABI types: `address`, `uint64`, `uint8`. -/
structure Widths (r : RowData) : Prop where
  scope : r.scope < 2^160
  start : r.start < 2^64
  height : r.height < 2^8
  rights : r.rights < 2^8
  era : r.era < 2^64
  epoch : r.epoch < 2^64

theorem widths_load (w : Nat → Nat) (k : Nat) : Widths (loadData w k) := by
  exact ⟨by simp only [loadData]; omega, by simp only [loadData]; omega, by simp only [loadData]; omega,
    by simp only [loadData]; omega, by simp only [loadData]; omega, by simp only [loadData]; omega⟩

/-- Every row `rowAt` returns fits the ABI types, so the encoder's masks
change nothing. -/
theorem widths (s : Sevm) (b : Devm) (z : Nat) : Widths (rowView s b z) := by
  have wb : Widths blank := ⟨by simp [blank], by simp [blank], by simp [blank], by simp [blank],
    by simp [blank], by simp [blank]⟩
  have wg : Widths (genesisData s b) := ⟨by simp [genesisData], by simp [genesisData],
    by simp [genesisData], by simp [genesisData], by simp [genesisData], by simp [genesisData]⟩
  have wr : Widths (rawRow s b z) := by
    unfold rawRow
    dsimp only
    split
    · split
      · exact wb
      · exact wg
    · exact widths_load _ _
  unfold rowView
  dsimp only
  split
  · exact wr
  · exact wb

theorem maskL (xs : Bytes) {k : Nat} (v : Nat) (hlen : xs.length ≤ 32) (hx : Bytes.toNat xs = 2^k - 1)
    (hk : k ≤ 256) : Bytes.toB256 xs &&& Nat.toB256 v = Nat.toB256 (v % 2^k) := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
  have q := Nat.one_le_two_pow (n := k)
  rw [lit_eq xs hlen, and_eq, hx, Nat.mod_eq_of_lt (show 2^k - 1 < 2^256 by omega), Nat.and_comm,
    and_low_mask, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

theorem maskR (xs : Bytes) {k : Nat} (v : Nat) (hlen : xs.length ≤ 32) (hx : Bytes.toNat xs = 2^k - 1)
    (hk : k ≤ 256) : Nat.toB256 v &&& Bytes.toB256 xs = Nat.toB256 (v % 2^k) := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
  have q := Nat.one_le_two_pow (n := k)
  rw [lit_eq xs hlen, and_eq, hx, Nat.mod_eq_of_lt (show 2^k - 1 < 2^256 by omega),
    and_low_mask, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

/-- A masked word just written. -/
macro "mk" : tactic => `(tactic|
  first
  | exact maskL _ _ (by decide) (by decide) (by norm_num)
  | exact maskR _ _ (by decide) (by decide) (by norm_num))

set_option hygiene false in
/-- Extend the encoded words by the word just written (`v` its value). -/
macro "wput " W:ident w:term:max v:term:max : tactic => `(tactic|
  replace $W := (($W).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := $w)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact $v))

set_option hygiene false in
/-- Words below `fe` (the row) survive the last write. -/
macro "kpk" : tactic => `(tactic|
  replace kp := fun j (hj : j + 32 ≤ fe) => (kk j (by omega)).trans (kp j hj))

/-- The end of the encoder: the words written and the stack. -/
abbrev RowOut (L : Nat) (M : Mem) (S : List B256) (G fe : Nat) (ws : List Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ x = Nat.toB256 (fe + 288) ∧ Mem.Wf m ∧ m.size % 32 = 0 ∧
    fe + 288 ≤ m.size ∧ m.size ≤ L ∧ mword m 64 = Nat.toB256 fe ∧ WordsAt m fe ws ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 600

theorem RowOut.ret {L fe : Nat} {ws : List Nat} (o : Outcome) (h : RowOut L M S G fe ws o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The `Row` encoder (entry 101, tail 179) from a row at `x` with its key at
`y`, both below the free pointer `fe`. -/
theorem encodeExact {x y fe L : Nat} {r : RowData} (fork : CoveredFork s.benvStat.fork)
    (row : RowAt M 128 fe x y r) (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe)
    (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : fe + 288 ≤ L)
    (fin : fe ≤ M.size) (room : S.length ≤ 1000)
    (gas : 600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 fe :: Nat.toB256 x :: tag :: S) M G) t_40b7_c101
      (RowOut L M S G fe [r.id, r.material, r.scope % 2^160, r.start % 2^64, r.height % 2^8,
        r.rights % 2^8, r.stamp, r.era % 2^64, r.epoch % 2^64]) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨rlo, rhi, qlo, qhi, ptr, hstamp, hera, hepoch, hid, hmat, hscope, hstart, hheight, hrights⟩ := row
  have kp : ∀ j, j + 32 ≤ fe → mword M j = mword M j := fun _ _ => rfl
  unfold t_40b7_c101
  fpay 48
  fwalk 10
  rd (x)
  rw [ptr]
  fwalk 1
  rd (y)
  rw [hid]
  fwalk 1
  wr (fe)
  kpk
  have W : WordsAt Mw fe [r.id] := ⟨vk, trivial⟩
  fpay 31
  fwalk 3
  rd (y + 32)
  rw [(kp (y + 32) (by omega)).trans hmat]
  fwalk 3
  wr (fe + 32)
  kpk
  wput W r.material vk
  fpay 37
  fwalk 4
  rd (y + 64)
  rw [(kp (y + 64) (by omega)).trans hscope]
  fwalk 4
  wr (fe + 64)
  kpk
  wput W (r.scope % 2^160) (vk.trans (by mk))
  fpay 37
  fwalk 4
  rd (y + 96)
  rw [(kp (y + 96) (by omega)).trans hstart]
  fwalk 4
  wr (fe + 96)
  kpk
  wput W (r.start % 2^64) (vk.trans (by mk))
  fpay 37
  fwalk 4
  rd (y + 128)
  rw [(kp (y + 128) (by omega)).trans hheight]
  fwalk 4
  wr (fe + 128)
  kpk
  wput W (r.height % 2^8) (vk.trans (by mk))
  fpay 37
  fwalk 4
  rd (y + 160)
  rw [(kp (y + 160) (by omega)).trans hrights]
  fwalk 4
  wr (fe + 160)
  kpk
  wput W (r.rights % 2^8) (vk.trans (by mk))
  fpay 44
  fwalk 2
  refine Reaches.jump (g := t_4125_c179) rfl ?_
  unfold t_4125_c179
  fwalk 4
  rd (x + 32)
  rw [(kp (x + 32) (by omega)).trans hstamp]
  fwalk 3
  wr (fe + 192)
  kpk
  wput W r.stamp vk
  fpay 37
  fwalk 4
  rd (x + 64)
  rw [(kp (x + 64) (by omega)).trans hera]
  fwalk 4
  wr (fe + 224)
  kpk
  wput W (r.era % 2^64) (vk.trans (by mk))
  fpay 37
  fwalk 4
  rd (x + 96)
  rw [(kp (x + 96) (by omega)).trans hepoch]
  fwalk 4
  wr (fe + 256)
  wput W (r.epoch % 2^64) (vk.trans (by mk))
  fpay 28
  fwalk 4
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, wf, al, by omega, hM, fp, W, by omega⟩

/-- `rowAt(row)` returns the ABI encoding of `rowView`: the stored row, or
era 1's computed genesis row 0, blanked when its era or its group's epoch is
stale. The decoder reverts a row number of 2^128 or more. -/
theorem rowAt_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = rowSelector) (width : cdw s 4 < 2^128) (gh : GenesisHashes s b)
    (gas : 30000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = abiRow (rowView s b (cdw s 4)) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 228) (cost := 133) (f := t_02c1_c228) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_02c1_c228
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 94) (g := t_409e_c94) rfl (decodeExact fork lo hi width (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL4096⟩ : ∃ L, L = 4096 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 416 := by subst hL4096; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_02cf_c228
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L) fork hLb width (gh.state sb1) wf fp al hL hM (by omega) (by decide) (by simp)
      (by rw [startSize]) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, xr, yr, fe, sa2, eq2, row2, room2, flo, fhi, _⟩ :=
    rowLookup (n := 0) fork ⟨wf, fp, by decide, by norm_num⟩ width run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  have cm2 := calc_mono af2.cap
  have fr : mword m2 64 = Nat.toB256 fe := room2.free
  have fin : fe ≤ m2.size := by
    have := af2.fin
    rw [fr, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [rowView_state sb1] at row2
  obtain ⟨K, hK⟩ : ∃ K, K = L + 288 := ⟨_, rfl⟩
  have cK : calculateMemoryGasCost K = 447 := by subst hK hL4096; decide
  have wf := af2.wf
  have al := af2.al
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have fp := fr
  try unfold t_02d4_c228
  fpay 30
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.callRet (j := 101) (g := t_40b7_c101) rfl
    (encodeExact (L := K) fork row2 (by omega) wf fr al (by omega) (by omega) (by omega) fin (by simp)
      (by omega)) RowOut.ret fun D q _ => ?_
  obtain ⟨b3, x3, m3, g3, e3, hx3, wf3, al3, top3, cap3, fp3, W, hg3⟩ := q
  cases e3
  have cm3 := calc_mono cap3
  have w := widths s b (cdw s 4)
  rw [Nat.mod_eq_of_lt w.scope, Nat.mod_eq_of_lt w.start, Nat.mod_eq_of_lt w.height,
    Nat.mod_eq_of_lt w.rights, Nat.mod_eq_of_lt w.era, Nat.mod_eq_of_lt w.epoch] at W
  refine returnFrom (g := t_01bb_c228) (f := fe) (e := fe + 288) rfl hx3 fp3 al3 (by omega) (by omega)
    top3 (by omega) (by simp) (by omega) ?_
  rw [show fe + 288 - fe = 32 * (rowWords (rowView s b (cdw s 4))).length by simp [rowWords]]
  exact read_wordsAt _ W

end Blanc.Lift.FlatSafeOwner.Views
