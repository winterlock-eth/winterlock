import FlatV.VoteReady

/-! The nonce check of `_validate` (entry 126), forward: a message signs
nonce word 0; a transaction reads the envelope's nonce, asks the caller for
`nonce()` with a static call, and passes when the answer is that nonce plus
one. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with the known word `v`, the state and the memory unchanged. -/
abbrev LeafW (b : Devm) (M : Mem) (S : List B256) (G c : Nat) (v : B256) (o : Outcome) : Prop :=
  ∃ g, o = .returned (St b (v :: S) M g) ∧ G ≤ g + c

theorem LeafW.ret {b : Devm} {M : Mem} {S : List B256} {G c : Nat} {v : B256} (o : Outcome)
    (h : LeafW b M S G c v o) : ∃ D, o = .returned D := let ⟨_, e, _⟩ := h; ⟨_, e⟩

/-- Normalise the stack after `SWAP`s left as `List.set`. -/
macro "lset" : tactic => `(tactic| try simp only [List.set, Fin.val_zero, Fin.val_one, Fin.isValue])

set_option hygiene false in
/-- An arm whose signed comparison of literal words is false. -/
macro "sbad" : tactic => `(tactic| (
  exfalso
  first
  | (revert h; decide +kernel)
  | (onorm at h; simp only [sltN, sgtN] at h; revert h; decide +kernel)
  | vlitbad))

/-- `abi.decode(returndata, (uint256))` (entry 190) of the 32-byte answer at 738. -/
theorem decode190 {w : B256} (fork : CoveredFork s.benvStat.fork) (hw : mword M 738 = w)
    (al : M.size % 32 = 0) (hi : 770 ≤ M.size) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 738 :: Nat.toB256 (738 + 32) :: tag :: S) M G) t_4861_c190
      (LeafW b M S G 200 w) := by
  have push := fork.rules_push0
  unfold t_4861_c190
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · sbad
  try unfold t_4871_c190
  fpay 32
  fwalk 2
  rd (738)
  rw [hw]
  fwalk 3
  exact Reaches.ret ⟨_, rfl, by omega⟩

/-- The caller word under the address mask. -/
theorem caller_mask (s : Sevm) :
    (Nat.toB256 1461501637330902918203684832716283019655932542975 &&& s.caller.toB256) = s.caller.toB256 := by
  have eq : s.caller.toB256 = Nat.toB256 (Sign.account s) := (toB256_toNat _).symm
  have bound := Sign.account_lt s
  rw [eq, and_eq, Nat.mod_eq_of_lt (by decide : 1461501637330902918203684832716283019655932542975 < 2^256),
    Nat.mod_eq_of_lt (by omega : Sign.account s < 2^256), Nat.and_comm,
    show 1461501637330902918203684832716283019655932542975 = 2^160 - 1 by decide, and_low_mask,
    Nat.mod_eq_of_lt bound]

/-- The first four bytes of a word in memory. -/
theorem selector_at {m : Mem} {i : Nat} {w : B256} (h : mword m i = w)
    (hw : w.toBytes.take 4 = [0xaf, 0xfe, 0xd0, 0xe0]) : (m.read i 4).1 = [0xaf, 0xfe, 0xd0, 0xe0] := by
  have sp := read_split m i 4 28
  simp only [Nat.reduceAdd] at sp
  rw [read_word, h] at sp
  have l4 : (m.read i 4).1.length = 4 := by rw [read_fst, sliceD_length]
  rw [← hw, sp, List.take_left' l4]

/-- The answer word the call wrote at 738. -/
theorem nonce_word {Mw : Mem} (wf : Mem.Wf Mw) :
    mword ((Mw.extends [(738, 4), (738, 32)]).write 738 (toU8 (be 32 (Sign.nonce s + 1)))) 738 =
      Nat.toB256 (Sign.nonce s + 1) := by
  have hlen : (toU8 (be 32 (Sign.nonce s + 1))).length = 32 := by rw [toU8_length, be_length]
  unfold mword
  rw [read_write_in (by mem_disch) le_rfl (by omega), Nat.sub_self, List.sliceD, List.drop_zero,
    List.takeD_eq_take _ (by omega), List.take_of_length_le (by omega), toB256_toU8_be]

/-- From the static call to `nonce()` (t_152d) to the vote (join 25): the
caller answers the envelope's nonce plus one. Storage and nonempty code
are kept; memory grows to the answer's end. -/
theorem nonceCall {b0 : Devm} {L : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (ans : NonceAnswer s b0) (st : b.getStor = b0.getStor) (kept : Sign.CodeKept b0 b)
    (nb : Sign.nonce s + 1 < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 738) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (h800 : 800 ≤ L) (fin : 738 ≤ M.size) (room : S.length ≤ 40)
    (gas : 530000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) (bound : G < 2^256)
    (k : ∀ u m g, u.getStor = b0.getStor → Sign.CodeKept b0 u → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 530000 →
      Reaches prog s (St u (Nat.toB256 (Sign.nonce s) :: S) m g) t_15d1_c25 P) :
    Reaches prog s (St b (Nat.toB256 (Sign.nonce s + 1) :: Nat.toB256 (Sign.nonce s) :: S) M G)
      t_152d_c126 P := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  obtain ⟨plain, V, hV, runs⟩ := ans.answer b st kept
  unfold t_152d_c126
  fpay 46
  fwalk 1
  refine Reaches.back (fun _ h => rx_caller (by wroom) h) ?_
  fwalk 2
  refine Reaches.top_eq (y := s.caller.toB256) (by onorm; exact caller_mask s) ?_
  fwalk 2
  rdfp
  fwalk 6
  wrt (738)
  have cg1 := calc_mono grow
  have sel : (Mw.read 738 4).1 = [0xaf, 0xfe, 0xd0, 0xe0] := selector_at vk (by decide +kernel)
  have s1 : Mw.size ≤ max M.size (738 + 63) := top
  clear top
  fpay 42
  fwalk 4
  rdfp
  fwalk 6
  onorm
  refine Reaches.staticcallAll (V := V) (out := toU8 (be 32 (Sign.nonce s + 1))) fork ans.depth (by wroom)
    (by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]) al (by vnum) (by vnum)
    (by rw [toAdr_toB256]; exact plain) (by rw [toAdr_toB256]; exact ans.regular)
    (by simp only [toAdr_toB256, toNat_toB256', Nat.reducePow, Nat.reduceMod]; rw [sel]; exact runs) (by omega)
    fun d dst dcode hrd dgas _ => ?_
  simp only [toNat_toB256', Nat.reducePow, Nat.reduceMod]
  have hx : (Mw.extends [(738, 4), (738, 32)]).size = Mw.size := by
    show memExtsSize Mw.size [(738, 4), (738, 32)] = Mw.size
    exact memExtsSize_two al (by omega) (by omega)
  have hlen : (toU8 (be 32 (Sign.nonce s + 1))).length = 32 := by rw [toU8_length, be_length]
  rw [List.take_of_length_le (le_of_eq hlen)]
  have size2 : ((Mw.extends [(738, 4), (738, 32)]).write 738 (toU8 (be 32 (Sign.nonce s + 1)))).size = Mw.size :=
    (Mem.size_write_of_size hx al hlen).trans (memExtSize_of_le al (by omega))
  have wf2 : Mem.Wf ((Mw.extends [(738, 4), (738, 32)]).write 738 (toU8 (be 32 (Sign.nonce s + 1)))) := by
    mem_disch
  have fp2 : mword ((Mw.extends [(738, 4), (738, 32)]).write 738 (toU8 (be 32 (Sign.nonce s + 1)))) 64 =
      Nat.toB256 738 := by
    rw [← fp]
    unfold mword
    mem_simp
  have w2 := nonce_word (s := s) wf
  generalize (Mw.extends [(738, 4), (738, 32)]).write 738 (toU8 (be 32 (Sign.nonce s + 1))) = m2 at size2 wf2 fp2 w2 ⊢
  have c2 : calculateMemoryGasCost m2.size = calculateMemoryGasCost Mw.size := by rw [size2]
  have al2 : m2.size % 32 = 0 := by omega
  clear al wf fp
  have al := al2
  have wf := wf2
  have fp := fp2
  have hM : m2.size ≤ L := by omega
  have hcm := calc_mono hM
  fpay 32
  fwalk 4
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vlitbad
  try unfold t_1576_c126
  fpay 57
  fwalk 6
  rdfp
  fwalk 1
  rw [hrd, hlen]
  fwalk 10
  wrfpt (770)
  have s3 : Mw.size ≤ max m2.size 127 := top
  clear top
  carry w2 738
  fpay 41
  fwalk 8
  lset
  have e770 : Nat.toB256 738 + Nat.toB256 32 = Nat.toB256 (738 + 32) := by vlit
  rw [e770]
  refine Reaches.callRet (j := 190) (g := t_4861_c190) rfl (decode190 fork w2 al (by omega) (by slen) (by omega))
    LeafW.ret fun D r _ => ?_
  obtain ⟨g4, e4, hg4⟩ := r
  cases e4
  try unfold t_159a_c126
  fpay 27
  fwalk 3
  refine Reaches.branchTo_cases (g := t_15d1_c25) rfl (fun h => ?_) (fun _ => ?_)
  · vlitbad
  exact k d Mw _ (dst.trans st) (Sign.CodeKept.trans kept dcode)
    (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)

/-- `_validate`'s nonce check (t_1501, from the flag to join 25): a message
signs nonce 0; a transaction signs the envelope's nonce after the caller's
answer. Storage and nonempty code are kept. -/
theorem nonceGuard {b0 : Devm} {L : Nat} {a b1 c e : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b0)
    (st : b.getStor = b0.getStor) (kept : Sign.CodeKept b0 b)
    (h384 : Sign.kind s ≠ 2 → 384 ≤ Sign.size s) (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (if Sign.kind s = 2 then 450 else 738)) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (h800 : 800 ≤ L)
    (fin : (if Sign.kind s = 2 then 450 else 738) ≤ M.size) (room : S.length ≤ 32)
    (gas : 531000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) (bound : G < 2^256)
    (k : ∀ u m g, u.getStor = b0.getStor → Sign.CodeKept b0 u → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 531000 →
      Reaches prog s (St u (Sign.voteNonce s :: Sign.flag s :: a :: b1 :: c :: e ::
        Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: S) m g) t_15d1_c25 P) :
    Reaches prog s (St b (Sign.flag s :: a :: b1 :: c :: e ::
      Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: S) M G) t_1501_c126 P := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_1501_c126
  fpay 29
  fwalk 4
  refine Reaches.branchTo_cases (g := t_15d1_c25) rfl (fun h => ?_) (fun h => ?_)
  · -- a transaction: the nonce check
    have k2 : Sign.kind s ≠ 2 := by
      intro e2
      rw [Sign.flag, ite_eq_left e2] at h
      exact absurd h (by decide)
    obtain ⟨nb, ans⟩ := tx k2
    have n384 := h384 k2
    rw [ite_eq_right k2] at fp fin
    try unfold t_1508_c126
    fpay 36
    fwalk 6
    refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl (slice147 fork (by vnum) (by vnum) (by slen) (by omega))
      Leaf2B.ret fun D r run => ?_
    obtain ⟨g1, rfl, -, -⟩ := Sign.cutSlice run
    obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
    have q1 := St.gas_inj (Outcome.returned_inj e1)
    refine Reaches.top_eq (y := Nat.toB256 32) (by vlit) ?_
    refine Reaches.second_eq' (y := Nat.toB256 (Sign.pos s + 352)) (by vlit) ?_
    try unfold t_1517_c126
    fpay 28
    fwalk 4
    refine Reaches.callRet (j := 148) (g := t_4812_c148) rfl (load148 fork (by slen) (by omega)) Leaf1B.ret
      fun D r run => ?_
    obtain ⟨g2, rfl⟩ := Sign.loadWord run
    obtain ⟨_, _, _, e2, hg2, le2⟩ := r
    have q2 := St.gas_inj (Outcome.returned_inj e2)
    refine Reaches.top_eq (y := Nat.toB256 (Sign.nonce s))
      (by rw [dataWord_eq, Nat.mod_eq_of_lt (by omega)]; rfl) ?_
    try unfold t_1520_c126
    fpay 36
    fwalk 7
    refine Reaches.callRet (j := 149) (g := t_484e_c149) rfl (add149 fork (by vnum) (by slen) (by omega)) Leaf1B.ret
      fun D r run => ?_
    obtain ⟨g3, rfl, -⟩ := Sign.addWord run
    obtain ⟨_, _, _, e3, hg3, le3⟩ := r
    have q3 := St.gas_inj (Outcome.returned_inj e3)
    refine Reaches.top_eq (y := Nat.toB256 (Sign.nonce s + 1)) (by vlit) ?_
    refine nonceCall fork ans st kept nb hLb wf fp al hL hM h800 fin (by slen) (by omega) (by omega)
      fun u m g su cu af hg => ?_
    have e : Sign.voteNonce s = Nat.toB256 (Sign.nonce s) := by rw [Sign.voteNonce, ite_eq_right k2]
    rw [← e]
    exact k u m g su cu af (by omega)
  · -- a message: nonce word 0
    have k2 : Sign.kind s = 2 := by
      by_contra n2
      rw [Sign.flag, ite_eq_right n2] at h
      exact h rfl
    rw [ite_eq_left k2] at fp fin
    refine Reaches.top_eq (y := Sign.voteNonce s) (by rw [Sign.voteNonce, ite_eq_left k2]; vlit) ?_
    exact k b M _ st kept (After.of wf al le_rfl fp (by omega) fin hM hLb) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
