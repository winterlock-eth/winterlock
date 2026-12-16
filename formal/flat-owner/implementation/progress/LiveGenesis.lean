import FlatV.LivePlanHash
import FlatV.GenesisRun

/-! Forward walks of the helpers of `_genesis(material)` (entry 143, in
LiveGenesisWalk): the operation range check (211), the fact encoder (198),
`Registration.fact` (135), `Registration.bind` (201, tail 212), the head
encoder (195), the context encoder (200) and `_genesisMaterial()` (142)
under any stack. The encoders and the two `require(result != 0)` checks
carry their values forward; the other callees' values come from the shared
backward lemmas on their runs. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-! ### Consecutive words and their hash -/

/-- `ws` as consecutive words from `i`. -/
def WordsAt (m : Mem) : Nat → List Nat → Prop
  | _, [] => True
  | i, w :: ws => mword m i = Nat.toB256 w ∧ WordsAt m (i + 32) ws

theorem WordsAt.keep {m m' : Mem} : ∀ {i : Nat} {ws : List Nat}, WordsAt m i ws →
    (∀ j, i ≤ j → j + 32 ≤ i + 32 * ws.length → mword m' j = mword m j) → WordsAt m' i ws
  | _, [], _, _ => trivial
  | i, w :: ws, ⟨h, t⟩, k => by
    have k' : ∀ j, i ≤ j → j + 32 ≤ i + 32 * (ws.length + 1) → mword m' j = mword m j := by
      simpa only [List.length_cons] using k
    exact ⟨(k' i (Nat.le_refl _) (by omega)).trans h, WordsAt.keep t fun j h1 h2 => k' j (by omega) (by omega)⟩

theorem WordsAt.snoc {m : Mem} {w : Nat} : ∀ {i : Nat} {ws : List Nat}, WordsAt m i ws →
    mword m (i + 32 * ws.length) = Nat.toB256 w → WordsAt m i (ws ++ [w])
  | i, [], _, v => ⟨by simpa using v, trivial⟩
  | i, x :: ws, ⟨h, t⟩, v => by
    simp only [List.length_cons] at v
    exact ⟨h, WordsAt.snoc t (by rw [show i + 32 + 32 * ws.length = i + 32 * (ws.length + 1) by omega]; exact v)⟩

theorem read_wordsAt {m : Mem} : ∀ {i : Nat} (ws : List Nat), WordsAt m i ws →
    (m.read i (32 * ws.length)).1 = toU8 (ws.flatMap (be 32))
  | i, [], _ => by
    apply List.eq_nil_of_length_eq_zero
    rw [read_fst, sliceD_length]
    rfl
  | i, w :: ws, ⟨h, t⟩ => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, read_succ, h, toBytes_toB256, read_wordsAt ws t,
      List.flatMap_cons, toU8_append]

theorem kec_wordsAt {m : Mem} {i : Nat} (ws : List Nat) (h : WordsAt m i ws) :
    Bytes.keccak (m.read i (32 * ws.length)).1 = Nat.toB256 (Hk (ws.flatMap (be 32))) := by
  rw [keccak_eq, read_wordsAt ws h, kec_toU8]

/-- A return with the known word `v`, memory below `a` kept and `Q` on the
memory after. -/
abbrev RetQ (L c : Nat) (M : Mem) (S : List B256) (G v a : Nat) (Q : Mem → Prop) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ x = Nat.toB256 v ∧ v ≤ m.size ∧ After L M m ∧
    (∀ j, j + 32 ≤ a → mword m j = mword M j) ∧ Q m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetQ.ret {L c v a : Nat} {M : Mem} {S : List B256} {G : Nat} {Q : Mem → Prop} (o : Outcome)
    (h : RetQ L c M S G v a Q o) : ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- A return with four more words and the free pointer at `q`. -/
abbrev Ret4 (L c : Nat) (M : Mem) (S : List B256) (G q : Nat) (o : Outcome) : Prop :=
  ∃ b' x0 x1 x2 x3 m g, o = .returned (St b' (x0 :: x1 :: x2 :: x3 :: S) m g) ∧
    mword m 64 = Nat.toB256 q ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem Ret4.ret {L c q : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret4 L c M S G q o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- A return with the known word `v`, the free pointer at `q` and the words
from 128 below `a` kept. -/
abbrev RetV (L c : Nat) (M : Mem) (S : List B256) (G v q a : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ x = Nat.toB256 v ∧ mword m 64 = Nat.toB256 q ∧
    After L M m ∧ Keeps M m a ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetV.ret {L c v q a : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : RetV L c M S G v q a o) : ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

set_option hygiene false in
/-- Carry a `WordsAt` fact across the last write, outside its window. -/
macro "wkeep " h:ident : tactic => `(tactic|
  replace $h := ($h).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega)))

set_option hygiene false in
/-- Extend a `WordsAt` fact by the word just written. -/
macro "wsnoc " h:ident w:term:max : tactic => `(tactic|
  replace $h := (($h).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := $w)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by wv)))

set_option hygiene false in
/-- Carry `Keeps M Mw f` across the last write, outside `[128, f)`. -/
macro "kkeep " h:ident m:term:max f:term:max : tactic => `(tactic|
  replace $h : Keeps $m Mw $f := fun i h1 h2 => (kk i (by omega)).trans ($h i h1 h2))

/-! ### The operation range check and the fact encoder -/

/-- The operation (or role) is one of the seven. -/
theorem op_fwd {op : B256} (fork : CoveredFork s.benvStat.fork) (hop : op.toNat < 7)
    (room : S.length ≤ 1000) (gas : 100 ≤ G) :
    Reaches prog s (St b (op :: tag :: S) M G) t_48ef_c211 (Leaf0 M S G 100) := by
  have push := fork.rules_push0
  unfold t_48ef_c211
  fpay 33
  fwalk 5
  refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [← toB256_toNat op] at h
    first
      | (onorm at h; simp only [flag_eq_zero] at h; omega)
      | (onorm at h; omega)
  · try unfold t_16f6_c29
    fpay 21
    fwalk 2
    exact Reaches.ret ⟨_, _, rfl, by omega⟩

/-- The fact encoder: type, role and profile at `a`; returns `a + 96`. -/
theorem factEnc_fwd {pa pf rl tp : B256} {a f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpa : pa = Nat.toB256 a) (hrl : rl.toNat < 7) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (ha : a + 96 ≤ L) (a96 : 96 ≤ a) (lo : 128 ≤ f) (fin : f ≤ a + 96)
    (room : S.length ≤ 990)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pa :: pf :: rl :: tp :: tag :: S) M G) t_4924_c198
      (RetQ L 400 M S G (a + 96) a (fun m => WordsAt m a [tp.toNat, rl.toNat, pf.toNat])) := by
  subst hpa
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ a → mword M j = mword M j := fun _ _ => rfl
  unfold t_4924_c198
  fpay 17
  fwalk 3
  wr (a)
  replace kp := fun j (hj : j + 32 ≤ a) => (kk j (Or.inl (by omega))).trans (kp j hj)
  have W : WordsAt Mw a [tp.toNat] := ⟨vk.trans (toB256_toNat _).symm, trivial⟩
  fpay 36
  fwalk 6
  refine Reaches.callRet (j := 211) (g := t_48ef_c211) rfl (op_fwd fork hrl (by slen) (by omega))
    Leaf0.ret fun D q _ => ?_
  obtain ⟨_, _, e1, hg1⟩ := q
  cases e1
  try unfold t_4934_c198
  fpay 29
  fwalk 7
  wr (a + 32)
  replace kp := fun j (hj : j + 32 ≤ a) => (kk j (Or.inl (by omega))).trans (kp j hj)
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc
    (w := rl.toNat) (by simpa using vk.trans (toB256_toNat _).symm)
  fpay 16
  fwalk 2
  wr (a + 64)
  replace kp := fun j (hj : j + 32 ≤ a) => (kk j (Or.inl (by omega))).trans (kp j hj)
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc
    (w := pf.toNat) (by simpa using vk.trans (toB256_toNat _).symm)
  fpay 26
  fwalk 3
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, W, by omega⟩

/-! ### `Registration.fact` and `Registration.bind` -/

/-- `Registration.fact(role, profile)`, whose hash is not zero. -/
theorem fact_fwd {pf rl : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hrl : rl.toNat < 7) (nz : Edit.factHash rl.toNat pf.toNat ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 128 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pf :: rl :: tag :: S) M G) t_1a62_c135
      (RetV L 1000 M S G (Edit.factHash rl.toNat pf.toNat) (f + 128) f) := by
  have shifts := fork.rules_shifts
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_1a62_c135
  fpay 60
  fwalk 6
  rdfp
  fwalk 8
  refine Reaches.callRet (j := 198) (g := t_4924_c198) rfl
    (factEnc_fwd (a := f + 32) fork (by wv) hrl hLb wf fp al hL hM (by omega) (by omega) lo (by omega) (by slen) (by omega))
    RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m1, g1, e1, hx, top1, af1, kp1, W, hg1⟩ := q
  cases e1
  subst hx
  have fp := (kp1 64 (by omega)).trans fp
  have wf := af1.wf
  have al := af1.al
  have grow1 := af1.grow
  have hM := af1.cap
  have hcm := calc_mono hM
  have kp : Keeps M m1 f := fun i _ h2 => kp1 i (by omega)
  try unfold t_1a98_c135
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f)
  have v0 : mword Mw f = Nat.toB256 96 := vk.trans (by wv)
  wkeep W
  kkeep kp M f
  fpay 16
  fwalk 2
  wrfp (f + 128)
  carry v0 f
  wkeep W
  kkeep kp M f
  fpay 104
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 96 48
  have hk := kec_wordsAt _ W
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  have e : Hk ([(Bytes.toB256 [7, 1, 21, 234, 40, 171, 206, 50, 149, 234, 194, 87, 238, 148, 144, 40, 30, 206, 3,
      37, 247, 166, 162, 150, 27, 209, 144, 165, 101, 115, 118, 62]).toNat, rl.toNat, pf.toNat].flatMap (be 32)) =
      Edit.factHash rl.toNat pf.toNat := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Edit.factHash, List.append_assoc]
    onorm
  rw [hk, e]
  fwalk 8
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    have hlt : Edit.factHash rl.toNat pf.toNat < 2^256 := by
      unfold Edit.factHash; rw [← Hk_mod]; exact Nat.mod_lt _ (by decide)
    onorm at h
    omega
  · try unfold t_0a22_c11
    fpay 29
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl, rfl, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, kp,
      by omega⟩

/-- `Registration.bind(prior, link)` with the link's three words at `lp`,
whose hash is not zero. -/
theorem bind_fwd {pl pr : B256} {lp ctx auth extra f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpl : pl = Nat.toB256 lp) (hl : lp + 96 ≤ f) (lp128 : 128 ≤ lp)
    (Lk : WordsAt M lp [ctx, auth, extra])
    (nz : Edit.bindHash pr.toNat ctx auth extra ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 800 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pl :: pr :: tag :: S) M G) t_38c9_c201
      (RetV L 800 M S G (Edit.bindHash pr.toNat ctx auth extra) (f + 192) f) := by
  subst hpl
  have shifts := fork.rules_shifts
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨c0, c1, c2, -⟩ := Lk
  have kp : Keeps M M f := fun _ _ _ => rfl
  unfold t_38c9_c201
  fpay 44
  fwalk 3
  rdfp
  fwalk 8
  wr (f + 32)
  kkeep kp M f
  have W : WordsAt Mw (f + 32) [0x202384909ba21247dcd5fdd05e078e71c86b7fc160060c939377e2356dd9ed02] :=
    ⟨vk.trans (by wv), trivial⟩
  carry c0 lp
  carry c1 (lp + 32)
  carry c2 (lp + 64)
  fpay 25
  fwalk 5
  wr (f + 64)
  kkeep kp M f
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := pr.toNat)
    (by simpa using vk.trans (toB256_toNat _).symm)
  carry c0 lp
  carry c1 (lp + 32)
  carry c2 (lp + 64)
  fpay 25
  fwalk 1
  rd (lp)
  rw [c0]
  fwalk 3
  wr (f + 96)
  kkeep kp M f
  wsnoc W ctx
  carry c1 (lp + 32)
  carry c2 (lp + 64)
  fpay 28
  fwalk 2
  rd (lp + 32)
  rw [c1]
  fwalk 3
  wr (f + 128)
  kkeep kp M f
  wsnoc W auth
  carry c2 (lp + 64)
  fpay 31
  fwalk 3
  rd (lp + 64)
  rw [c2]
  fwalk 3
  wr (f + 160)
  kkeep kp M f
  wsnoc W extra
  fpay 57
  fwalk 5
  refine Reaches.jump (g := t_1a98_c212) rfl ?_
  try unfold t_1a98_c212
  fwalk 2
  rdfp
  fwalk 6
  wr (f)
  have v0 : mword Mw f = Nat.toB256 160 := vk.trans (by wv)
  kkeep kp M f
  wkeep W
  fpay 16
  fwalk 2
  wrfp (f + 192)
  carry v0 f
  kkeep kp M f
  wkeep W
  fpay 116
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 160 60
  have hk := kec_wordsAt _ W
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceMul] at hk
  have e : Hk ([0x202384909ba21247dcd5fdd05e078e71c86b7fc160060c939377e2356dd9ed02, pr.toNat, ctx, auth,
      extra].flatMap (be 32)) = Edit.bindHash pr.toNat ctx auth extra := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Edit.bindHash, List.append_assoc]
  rw [hk, e]
  fwalk 8
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    have hlt : Edit.bindHash pr.toNat ctx auth extra < 2^256 := by
      unfold Edit.bindHash; rw [← Hk_mod]; exact Nat.mod_lt _ (by decide)
    onorm at h
    omega
  · try unfold t_0a22_c11
    fpay 29
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl, rfl, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, kp,
      by omega⟩

/-! ### The head and context encoders -/

set_option hygiene false in
/-- Carry the window fact `kp` (memory below `p` kept) across the last write. -/
macro "pkeep " h:ident p:term:max : tactic => `(tactic|
  replace $h := fun j (hj : j + 32 ≤ $p) => (kk j (Or.inl (by omega))).trans ($h j hj))

/-- The head encoder of `_genesis`: the write type, four zero words and the
six words of the row at `r`, at `p`; returns `p + 352`. -/
theorem headEnc_fwd {pp pr z2 z3 z4 z5 t : B256} {p r T x0 x1 f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpp : pp = Nat.toB256 p) (hpr : pr = Nat.toB256 r) (h2 : z2 = Nat.toB256 0) (h3 : z3 = Nat.toB256 0)
    (h4 : z4 = Nat.toB256 0) (h5 : z5 = Nat.toB256 0) (ht : t = Nat.toB256 T)
    (R : WordsAt M r [x0, x1, 0, 0, 0, 3]) (hr : r + 192 ≤ p) (r128 : 128 ≤ r) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 352 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 800 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pp :: pr :: z5 :: z4 :: z3 :: z2 :: t :: tag :: S) M G) t_4945_c195
      (RetQ L 800 M S G (p + 352) p (fun m => WordsAt m p [T, 0, 0, 0, 0, x0, x1, 0, 0, 0, 3])) := by
  subst hpp hpr h2 h3 h4 h5 ht
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨r0, r1, r2, r3, r4, r5, -⟩ := R
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_4945_c195
  fpay 17
  fwalk 3
  wr (p)
  pkeep kp p
  have W : WordsAt Mw p [T] := ⟨vk, trivial⟩
  fpay 25
  fwalk 5
  wr (p + 32)
  pkeep kp p
  wsnoc W 0
  fpay 31
  fwalk 7
  wr (p + 64)
  pkeep kp p
  wsnoc W 0
  fpay 25
  fwalk 5
  wr (p + 96)
  pkeep kp p
  wsnoc W 0
  fpay 28
  fwalk 6
  wr (p + 128)
  pkeep kp p
  wsnoc W 0
  fpay 43
  fwalk 9
  rd (r)
  rw [kp r (by omega), r0]
  fwalk 1
  wr (p + 160)
  pkeep kp p
  wsnoc W x0
  fpay 31
  fwalk 3
  rd (r + 32)
  rw [kp (r + 32) (by omega), r1]
  fwalk 3
  wr (p + 192)
  pkeep kp p
  wsnoc W x1
  fpay 37
  fwalk 4
  rd (r + 64)
  rw [kp (r + 64) (by omega), r2]
  fwalk 4
  wr (p + 224)
  pkeep kp p
  wsnoc W 0
  fpay 37
  fwalk 4
  rd (r + 96)
  rw [kp (r + 96) (by omega), r3]
  fwalk 4
  wr (p + 256)
  pkeep kp p
  wsnoc W 0
  fpay 37
  fwalk 4
  rd (r + 128)
  rw [kp (r + 128) (by omega), r4]
  fwalk 4
  wr (p + 288)
  pkeep kp p
  wsnoc W 0
  fpay 37
  fwalk 4
  rd (r + 160)
  rw [kp (r + 160) (by omega), r5]
  fwalk 4
  wr (p + 320)
  pkeep kp p
  wsnoc W 3
  fpay 51
  fwalk 2
  refine Reaches.jump (g := t_3060_c62) rfl ?_
  try unfold t_3060_c62
  fwalk 10
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, W, by omega⟩

/-- The context encoder of `_genesis`: domain, target 0 and the head's three
words at `h`, at `p`; returns `p + 160`. -/
theorem ctxEnc_fwd {pp ph z d : B256} {p h dom hd f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpp : pp = Nat.toB256 p) (hph : ph = Nat.toB256 h) (hz : z = Nat.toB256 0) (hd' : d = Nat.toB256 dom)
    (H : WordsAt M h [hd, 0, 1]) (hh : h + 96 ≤ p) (h128 : 128 ≤ h) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pp :: ph :: z :: d :: tag :: S) M G) t_49ec_c200
      (RetQ L 500 M S G (p + 160) p (fun m => WordsAt m p [dom, 0, hd, 0, 1])) := by
  subst hpp hph hz hd'
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨c0, c1, c2, -⟩ := H
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_49ec_c200
  fpay 17
  fwalk 3
  wr (p)
  pkeep kp p
  have W : WordsAt Mw p [dom] := ⟨vk, trivial⟩
  fpay 28
  fwalk 6
  wr (p + 32)
  pkeep kp p
  wsnoc W 0
  fpay 43
  fwalk 9
  rd (h)
  rw [kp h (by omega), c0]
  fwalk 1
  wr (p + 64)
  pkeep kp p
  wsnoc W hd
  fpay 37
  fwalk 4
  rd (h + 32)
  rw [kp (h + 32) (by omega), c1]
  fwalk 4
  wr (p + 96)
  pkeep kp p
  wsnoc W 0
  fpay 37
  fwalk 4
  rd (h + 64)
  rw [kp (h + 64) (by omega), c2]
  fwalk 4
  wr (p + 128)
  pkeep kp p
  wsnoc W 1
  fpay 45
  fwalk 2
  refine Reaches.jump (g := t_0979_c10) rfl ?_
  try unfold t_0979_c10
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, W, by omega⟩

/-! ### `_genesisMaterial()` under any stack -/

/-- `materialRun` (entry 142) with room for a deep caller stack. -/
theorem materialWide {n : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork) (size : M.size = n)
    (h32 : n % 32 = 0) (big : 32 ≤ n) (len : S.length ≤ 1000) (gas : 2800 ≤ G)
    (tail : ∀ (u : Devm) (v : B256) (m : Mem) (g : Nat), u.state = b.state → m.size = n →
      (Mem.Wf M → Mem.Wf m) → (Mem.Wf M → ∀ i, 32 ≤ i → mword m i = mword M i) → G ≤ g + 2800 →
      P (.returned (St u (v :: S) m g))) :
    Reaches prog s (St b (tag :: S) M G) t_13e9_c142 P := by
  have push := fork.rules_push0
  unfold t_13e9_c142
  fpay 8
  fwalk 4
  refine Reaches.extcodesize fork (by wroom) (by omega) fun g1 _ _ => ?_
  fpay 6
  fwalk 2
  fpay 10
  refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun _ => ?_)
  · unfold t_13f4_c142
    fpay 10
    fwalk 4
    fpay 103
    fby rx_extcodecopyC fork size h32 (by onorm; omega)
      (by rw [access_again]; onorm; rfl)
    fpay 4
    fwalk 2
    fpay 3
    fby rx_mloadN rfl (by rw [Mem.size_write_of_size size h32 (bytesSliceD_length _ _ _ _),
      memExtSize_of_le h32 (by onorm; omega)]) h32 (by onorm; omega) rfl (by wroom)
    fpay 3
    fwalk 1
    fpay 8
    refine Reaches.ret (tail _ _ _ _ ?_ ?_ ?_ ?_ (by omega))
    · rw [temporalAccountAccessBase_state,temporalAccountAccessBase_state]
    · rw [Mem.size_write_of_size size h32 (bytesSliceD_length _ _ _ _),
        memExtSize_of_le h32 (by onorm; omega)]
    · exact fun wf => wf.write _ _
    · intro wf i hi
      unfold mword
      rw [read_write_disj wf (.inr (by rw [bytesSliceD_length]; onorm; omega))]
  · unfold t_03fd_c2
    fpay 12
    fwalk 2
    exact Reaches.ret (tail _ _ _ _ (temporalAccountAccessBase_state _ _) size id (fun _ _ _ => rfl)
      (by omega))

/-- `_genesisMaterial()` as a scratch-only callee, under any stack. -/
theorem materialWide_fwd (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M) (al : M.size % 32 = 0)
    (big : 64 ≤ M.size) (room : S.length ≤ 1000) (gas : 2800 ≤ G) :
    Reaches prog s (St b (tag :: S) M G) t_13e9_c142 (Scr1 M S G 2800) :=
  materialWide fork rfl al (by omega) room gas fun u v m g _ sz wfm km hg =>
    ⟨u, v, m, g, rfl, sz, ⟨wfm wf, fun j hj => km wf j (by omega)⟩, hg⟩

/-! ### Helpers for `_genesis(material)` -/

theorem lsfId_lt : Flat.Storage.lsfId < 2^256 := by unfold Flat.Storage.lsfId; decide

end Blanc.Lift.FlatSafeOwner.Live
