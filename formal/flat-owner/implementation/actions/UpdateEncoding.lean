import FlatV.UpdateEntry
import FlatV.LiveDigest
import FlatV.LiveGenesis
import FlatV.EditDigest

/-! Encoders shared by `editDigest` and the deleting branch: the width checks
of a `Key calldata` field (181, 182), the `Key` encoder from calldata (197)
and the digest body encoder (129). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Two machine states over bases that agree stay equal under a new stack. -/
theorem St.restack {b b' : Devm} {S S' S0 : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : St b S0 M G = St b' S0 M' G' := by
  have hM := St.memory_inj h
  have hG := St.gas_inj h
  subst hM hG
  have e1 : St b S0 M G = St (St b S M G) S0 M G := rfl
  have e2 : St b' S0 M G = St (St b' S' M G) S0 M G := rfl
  rw [e1, e2, h]

/-- A return with the arguments popped, memory grown below `L`, the words
below `a` kept, at most `c` spent out of the potential. -/
abbrev Ret0K (L c : Nat) (M : Mem) (S : List B256) (G a : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ After L M m ∧ a + 192 ≤ m.size ∧
    (∀ j, j + 32 ≤ a → mword m j = mword M j) ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem Ret0K.ret {L c a : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret0K L c M S G a o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

theorem and160r (n : Nat) : n &&& 1461501637330902918203684832716283019655932542975 = n % 2^160 := by
  rw [Nat.and_comm]
  exact mask160 n

theorem and8r (n : Nat) : n &&& 255 = n % 256 := by
  rw [Nat.and_comm]
  exact mask8 n

set_option hygiene false in
/-- Close an arm whose mask check contradicts the calldata width. -/
macro "badw" : tactic => `(tactic| (
  (try onorm at h) <;>
  (try simp only [mask160, mask8, and160r, and8r, Nat.reducePow] at h) <;>
  (try bad)))

/-- The `address` check of a calldata word (entry 181). -/
theorem arg160_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^160) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f19_c181 (Leaf1 M S G 200) := by
  unfold t_3f19_c181
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · badw
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The `uint8` check of a calldata word (entry 182). -/
theorem arg8_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^8) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f3c_c182 (Leaf1 M S G 200) := by
  unfold t_3f3c_c182
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · badw
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The calldata key encoder (entry 197): the six words of `next` at `pos`. -/
theorem encodeKey_fwd {pos f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hp : pos + 192 ≤ L) (hpf : f ≤ pos) (lo : 128 ≤ f)
    (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 1500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 pos :: tag :: S) M G) t_45ff_c197
      (Ret0K L 1500 M S G pos) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have f1 := fits.account
  have f2 := fits.first
  have f3 := fits.depth
  have f4 := fits.mask
  simp only [keyWord, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at f1 f2 f3 f4
  have kp : ∀ j, j + 32 ≤ pos → mword M j = mword M j := fun _ _ => rfl
  unfold t_45ff_c197
  fpay 20
  cwalk 4
  wr (pos)
  pkeep kp pos
  fpay 34
  cwalk 8
  wr (pos + 32)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160_fwd (a := 132) (by decide) f1 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_462e_c197
  fpay 23
  cwalk 5
  wr (pos + 64)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 164) (by decide) f2 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_4649_c197
  fpay 23
  cwalk 5
  wr (pos + 96)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 196) (by decide) f3 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_465d_c197
  fpay 23
  cwalk 5
  wr (pos + 128)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 228) (by decide) f4 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_4671_c197
  fpay 23
  cwalk 5
  wr (pos + 160)
  pkeep kp pos
  fpay 22
  cwalk 2
  exact Reaches.ret ⟨_, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega, kp, by omega⟩

/-- The body encoder of `editDigest` (entry 129): target, the head's three
words at `j`, the key and the deadline at `p`; returns `p + 352`. -/
theorem encodeBody_fwd {p j dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hj : j + 96 ≤ f) (hj128 : 128 ≤ j) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 352 ≤ L) (hpf : f + 32 ≤ p) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 2500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 dl :: Nat.toB256 68 :: Nat.toB256 j ::
      Nat.toB256 (cdw s 36) :: tag :: S) M G) t_467b_c129
      (RetQ L 2500 M S G (p + 352) p (fun _ => True)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_467b_c129
  fpay 23
  fwalk 5
  wr (p)
  pkeep kp p
  fpay 43
  fwalk 9
  rd (j)
  fwalk 1
  wr (p + 32)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (j + 32)
  fwalk 4
  wr (p + 64)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (j + 64)
  fwalk 4
  wr (p + 96)
  pkeep kp p
  fpay 49
  fwalk 2
  refine Reaches.jump (g := t_46cd_c193) rfl ?_
  try unfold t_46cd_c193
  fwalk 7
  try onorm
  refine Reaches.callRet (j := 197) (g := t_45ff_c197) rfl
    (encodeKey_fwd (pos := p + 128) fork fits hLb wf fp al hL hM (by omega) (by omega) lo (by omega) (by slen)
      (by omega)) Ret0K.ret fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, af1, -, kp1, hg1⟩ := r
  cases e1
  have fp : mword m1 64 = Nat.toB256 f := (kp1 64 (by omega)).trans fp
  have wf := af1.wf
  have al := af1.al
  have hM : m1.size ≤ L := af1.cap
  have hcm := calc_mono hM
  have gr1 := af1.grow
  try unfold t_46da_c193
  fpay 29
  fwalk 7
  wr (p + 320)
  fpay 34
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    fun j hj => (kk j (Or.inl (by omega))).trans ((kp1 j (by omega)).trans (kp j hj)), trivial, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
