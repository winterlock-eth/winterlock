import FlatV.ViewRead
import FlatV.LiveGenesis
import FlatV.HeadRead

/-! The ABI encoder of `head(uint64)` (entry 90, tail 11) and the parts it
shares with the `profileOf` encoder: an encoder reads a struct below the free
pointer `fe`, writes its words at `fe` (masking the narrow fields) and returns
the end of the encoding, leaving the free pointer at `fe`. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A mask of `k` low bits applied to a word, mask first. -/
theorem andMaskL (xs : Bytes) {k : Nat} (v : Nat) (hlen : xs.length ≤ 32) (hx : Bytes.toNat xs = 2^k - 1)
    (hk : k ≤ 256) : Bytes.toB256 xs &&& Nat.toB256 v = Nat.toB256 (v % 2^k) := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
  have q := Nat.one_le_two_pow (n := k)
  rw [lit_eq xs hlen, and_eq, hx, Nat.mod_eq_of_lt (show 2^k - 1 < 2^256 by omega), Nat.and_comm,
    and_low_mask, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

/-- A mask of `k` low bits applied to a word, word first. -/
theorem andMaskR (xs : Bytes) {k : Nat} (v : Nat) (hlen : xs.length ≤ 32) (hx : Bytes.toNat xs = 2^k - 1)
    (hk : k ≤ 256) : Nat.toB256 v &&& Bytes.toB256 xs = Nat.toB256 (v % 2^k) := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
  have q := Nat.one_le_two_pow (n := k)
  rw [lit_eq xs hlen, and_eq, hx, Nat.mod_eq_of_lt (show 2^k - 1 < 2^256 by omega),
    and_low_mask, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

/-- Two `ISZERO`s keep a Boolean word. -/
theorem boolWordCanon (x : Bool) :
    B256.eqCheck (B256.eqCheck (Nat.toB256 (if x then 1 else 0)) 0) 0 = Nat.toB256 (if x then 1 else 0) := by
  cases x <;> decide

/-- A masked word just written. -/
macro "vmask" : tactic => `(tactic|
  first
  | exact andMaskL _ _ (by decide) (by decide) (by norm_num)
  | exact andMaskR _ _ (by decide) (by decide) (by norm_num))

set_option hygiene false in
/-- Extend the encoded words by the word just written (`v` proves its value). -/
macro "vput " W:ident w:term:max v:term:max : tactic => `(tactic|
  replace $W := (($W).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := $w)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact $v))

set_option hygiene false in
/-- Words below `fe` (the struct read) survive the last write. -/
macro "vkeep" : tactic => `(tactic|
  replace kp := fun j (hj : j + 32 ≤ fe) => (kk j (by omega)).trans (kp j hj))

/-- The end of an encoder: the end pointer `fe + n` returned, the words `ws`
at `fe`, the free pointer still `fe`, at most `c` spent out of the potential. -/
abbrev WOut (L : Nat) (M : Mem) (S : List B256) (G fe n c : Nat) (ws : List Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ x = Nat.toB256 (fe + n) ∧ Mem.Wf m ∧
    m.size % 32 = 0 ∧ fe + n ≤ m.size ∧ m.size ≤ L ∧ mword m 64 = Nat.toB256 fe ∧ WordsAt m fe ws ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem WOut.ret {L fe n c : Nat} {ws : List Nat} (o : Outcome) (h : WOut L M S G fe n c ws o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The `Head` encoder (entry 90): digest, epoch and write count of the head
at `hp` below `fe`, the two counters masked to 64 bits. -/
theorem encodeHead {hp fe L : Nat} {h : HeadWords} (fork : CoveredFork s.benvStat.fork)
    (hin : HeadIn M 128 fe hp h) (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe)
    (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : fe + 96 ≤ L)
    (fin : fe ≤ M.size) (room : S.length ≤ 1000)
    (gas : 300 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 fe :: Nat.toB256 hp :: tag :: S) M G) t_4229_c90
      (WOut L M S G fe 96 300 [h.digest, h.epoch % 2^64, h.writes % 2^64]) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨hlo, hhi, hdig, hep, hwr⟩ := hin
  have kp : ∀ j, j + 32 ≤ fe → mword M j = mword M j := fun _ _ => rfl
  unfold t_4229_c90
  fpay 38
  fwalk 8
  rd (hp)
  rw [hdig]
  fwalk 1
  wr (fe)
  vkeep
  have W : WordsAt Mw fe [h.digest] := ⟨vk, trivial⟩
  fpay 37
  fwalk 4
  rd (hp + 32)
  rw [(kp (hp + 32) (by omega)).trans hep]
  fwalk 4
  wr (fe + 32)
  vkeep
  vput W (h.epoch % 2^64) (vk.trans (by vmask))
  fpay 37
  fwalk 4
  rd (hp + 64)
  rw [(kp (hp + 64) (by omega)).trans hwr]
  fwalk 4
  wr (fe + 64)
  vput W (h.writes % 2^64) (vk.trans (by vmask))
  fpay 41
  fwalk 2
  refine Reaches.jump (g := t_0a22_c11) rfl ?_
  unfold t_0a22_c11
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, wf, al, by omega, hM, fp, W, by omega⟩

end Blanc.Lift.FlatSafeOwner.Views
