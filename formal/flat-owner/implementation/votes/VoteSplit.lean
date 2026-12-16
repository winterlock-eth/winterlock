import FlatV.VoteSlice
import FlatV.SignSplit

/-! `SafeEnvelope.split` (entry 188), forward: the envelope's header words
decode (row below 2^128, kind at most 2), the proof length word is at most
32,768 and the proof fits the envelope. The exact words it returns are those
of the backward `Sign.split`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `abi.decode` of a `uint8` word (entry 182). -/
theorem arg8_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^8) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f3c_c182 (Leaf1B M S G 200) := by
  unfold t_3f3c_c182
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · vbad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

/-- `abi.decode` of a `uint128` word (entry 160), as `arg128_fwd` with the
upper gas fact. -/
theorem arg128B_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^128) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3cfc_c160 (Leaf1B M S G 200) := by
  unfold t_3cfc_c160
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · vbad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

/-- `abi.decode(envelope[:64], (uint128, uint8))` (entry 208). -/
theorem header_fwd {ptr : Nat} {last : B256} (fork : CoveredFork s.benvStat.fork) (hp : ptr < 2^65)
    (hl : last.toNat = ptr + 64) (w0 : cdw s ptr < 2^128) (w1 : cdw s (ptr + 32) < 2^8)
    (room : S.length ≤ 990) (gas : 1000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 ptr :: last :: tag :: S) M G) t_4a88_c208 (Leaf2B M S G 1000) := by
  have push := fork.rules_push0
  obtain rfl : last = Nat.toB256 (ptr + 64) := by rw [← toB256_toNat last, hl]
  unfold t_4a88_c208
  fpay 46
  cwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_4a99_c208
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128B_fwd (a := ptr) (by omega) w0 (by slen) (by omega)) Leaf1B.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, hg1, le1⟩ := r
  cases e1
  try unfold t_4aa2_c208
  fpay 39
  cwalk 8
  refine Reaches.second_eq' (y := Nat.toB256 (ptr + 32)) (by vlit) ?_
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := ptr + 32) (by omega) w1 (by slen) (by omega)) Leaf1B.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, hg2, le2⟩ := r
  cases e2
  try unfold t_4ab0_c208
  fpay 37
  cwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, by omega, by omega⟩

/-- The envelope facts the split checks. -/
structure Split (s : Sevm) : Prop where
  ptr : Sign.pos s < 2^65
  size : Sign.size s < 2^64
  row : Sign.row s < 2^128
  kind : Sign.kind s ≤ 2
  limit : Sign.proofLen s ≤ 32768
  fits : Sign.start s + Sign.proofLen s ≤ Sign.size s

set_option hygiene false in
/-- The start word after `and(0xffff, start)`. -/
macro "vmask" : tactic => `(tactic| first | (onorm; rw [mask]) | (onorm; simp only [mask]) |
  (onorm; congr 1; rw [Nat.and_comm]; exact mask) | (onorm; done))

set_option hygiene false in
/-- The `kind == 2` arm of a transaction envelope. -/
macro "kbad" : tactic => `(tactic| (exfalso; first
  | (onorm at h; rw [m8] at h; omega)
  | (onorm at h; simp only [m8] at h; omega)
  | (onorm at h; simp only [m8] at h; simp_all)
  | vbad))

/-- From the start word on (join 52): the proof length word, its bound, the proof and the evidence. -/
theorem splitTail_fwd {z0 u v w x : B256} (sp : Split s) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 3000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (Sign.start s) :: z0 :: u :: v :: w :: x ::
      Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: Nat.toB256 (Sign.size s) ::
      Nat.toB256 (Sign.pos s) :: tag :: S) M G) t_29e8_c52 (LeafSB M S G 3000) := by
  have push := fork.rules_push0
  obtain ⟨lo, hi⟩ := Sign.start_bounds s
  have st128 : 128 ≤ Sign.start s := by unfold Sign.start; split <;> decide
  have hp := sp.ptr
  have hs := sp.size
  have fits := sp.fits
  have limit := sp.limit
  have small : Sign.proofLen s < 2^256 := cdw_lt ..
  have mask : 65535 &&& Sign.start s = Sign.start s := by unfold Sign.start; split <;> decide
  unfold t_29e8_c52
  fpay 60
  swalk 3
  refine Reaches.top_eq (y := Nat.toB256 (Sign.start s)) (by vmask) ?_
  swalk 9
  refine Reaches.callRet (j := 146) (g := t_4ab9_c146) rfl
    (sub146 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨_, eq1, -⟩ := Sign.subWord run
  obtain rfl := pin1 eq1
  clear eq1 run
  refine Reaches.top_eq (y := Nat.toB256 (Sign.start s - 32)) (by vlit) ?_
  try unfold t_29fc_c52
  fpay 47
  swalk 7
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e2, hg2, le2⟩ := r
  cases e2
  obtain ⟨_, eq2, -, -⟩ := Sign.cutSlice run
  obtain ⟨rfl, rfl⟩ := pin2 eq2
  clear eq2 run
  rw [sub_lit (by omega : Sign.start s - 32 ≤ Sign.start s) (by omega : Sign.start s < 2^256),
    Nat.sub_sub_self (by omega : 32 ≤ Sign.start s),
    add_lit (by omega : Sign.pos s + (Sign.start s - 32) < 2^256)]
  try unfold t_2a08_c52
  fpay 38
  swalk 4
  refine Reaches.callRet (j := 148) (g := t_4812_c148) rfl
    (load148 fork (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e3, hg3, le3⟩ := r
  cases e3
  obtain ⟨_, eq3⟩ := Sign.loadWord run
  obtain rfl := pin1 eq3
  clear eq3 run
  rw [dataWord_eq, Nat.mod_eq_of_lt (by omega : Sign.pos s + (Sign.start s - 32) < 2^256)]
  change Reaches _ _ (St _ (Nat.toB256 (Sign.proofLen s) :: _) _ _) _ _
  try unfold t_2a11_c52
  fpay 51
  swalk 8
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_2a21_c52
  fpay 50
  swalk 8
  refine Reaches.callRet (j := 149) (g := t_484e_c149) rfl
    (add149 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e4, hg4, le4⟩ := r
  cases e4
  obtain ⟨_, eq4, -⟩ := Sign.addWord run
  obtain rfl := pin1 eq4
  clear eq4 run
  rw [add_lit (by omega : Sign.start s + Sign.proofLen s < 2^256)]
  try unfold t_2a2e_c52
  fpay 50
  swalk 8
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Leaf2B.ret fun D r _ => ?_
  obtain ⟨_, _, _, _, e5, hg5, le5⟩ := r
  cases e5
  try unfold t_2a3b_c52
  fpay 60
  swalk 12
  refine Reaches.callRet (j := 149) (g := t_484e_c149) rfl
    (add149 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e6, hg6, le6⟩ := r
  cases e6
  obtain ⟨_, eq6, -⟩ := Sign.addWord run
  obtain rfl := pin1 eq6
  clear eq6 run
  rw [add_lit (by omega : Sign.start s + Sign.proofLen s < 2^256)]
  try unfold t_2a4c_c52
  fpay 44
  swalk 6
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Leaf2B.ret fun D r _ => ?_
  obtain ⟨_, _, _, _, e7, hg7, le7⟩ := r
  cases e7
  try unfold t_2a57_c52
  fpay 65
  swalk 15
  exact Reaches.ret ⟨_, [_, _, _, _, _, _], _, rfl, by omega, by omega⟩

/-- `SafeEnvelope.split` (entry 188) of an envelope with the `Split` facts:
it returns six words (the evidence, the proof, the kind and the row; their
values are the backward `Sign.split`'s), memory unchanged. -/
theorem split_fwd (sp : Split s) (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 900)
    (gas : 6000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: tag :: S) M G) t_299c_c188
      (LeafSB M S G 6000) := by
  have push := fork.rules_push0
  obtain ⟨lo, hi⟩ := Sign.start_bounds s
  have st128 : 128 ≤ Sign.start s := by unfold Sign.start; split <;> decide
  have hp := sp.ptr
  have hs := sp.size
  have fits := sp.fits
  have hr := sp.row
  have hk := sp.kind
  unfold t_299c_c188
  fpay 63
  cwalk 13
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨_, eq1, -, -⟩ := Sign.cutSlice run
  obtain ⟨rfl, rfl⟩ := pin2 eq1
  clear eq1 run
  refine Reaches.top_eq (y := Nat.toB256 64) (by vlit) ?_
  refine Reaches.second_eq' (y := Nat.toB256 (Sign.pos s)) (by vlit) ?_
  try unfold t_29af_c188
  fpay 50
  cwalk 8
  refine Reaches.callRet (j := 208) (g := t_4a88_c208) rfl
    (header_fwd (ptr := Sign.pos s) fork hp (by vnum) hr (by unfold Sign.kind at hk; omega) (by slen)
      (by omega)) Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e2, hg2, le2⟩ := r
  cases e2
  obtain ⟨_, eq2, -, -⟩ := Sign.header hp run
  obtain ⟨rfl, rfl⟩ := pin2 eq2
  clear eq2 run
  change Reaches _ _ (St _ (Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: _) _ _) _ _
  try unfold t_29bc_c188
  fpay 65
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_29d1_c188
  fpay 51
  cwalk 8
  by_cases msg : Sign.kind s = 2
  · have st : Sign.start s = 128 := by unfold Sign.start; simp [msg]
    refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
    · vbad
    try unfold t_29e5_c188
    fpay 64
    cwalk 2
    refine Reaches.top_eq (y := Nat.toB256 (Sign.start s)) (by rw [st]; vlit) ?_
    refine Reaches.mono (splitTail_fwd sp fork (by slen) (by omega)) fun o h => ?_
    obtain ⟨b', X, g', e, hg, le⟩ := h
    exact ⟨b', X, g', e, by omega, by omega⟩
  · have st : Sign.start s = 416 := by unfold Sign.start; simp [msg]
    have m8 : 255 &&& Sign.kind s = Sign.kind s := by rw [Nat.and_comm, and_8]; omega
    refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
    · try unfold t_29de_c188
      fpay 74
      cwalk 2
      refine Reaches.jump (g := t_29e8_c52) rfl ?_
      refine Reaches.top_eq (y := Nat.toB256 (Sign.start s)) (by rw [st]; vlit) ?_
      refine Reaches.mono (splitTail_fwd sp fork (by slen) (by omega)) fun o h => ?_
      obtain ⟨b', X, g', e, hg, le⟩ := h
      exact ⟨b', X, g', e, by omega, by omega⟩
    · kbad

end Blanc.Lift.FlatSafeOwner.Live.Vote
