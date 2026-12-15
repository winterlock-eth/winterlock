import FlatV.InitFact
import OwnerEvm.Fwd

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword Keeps)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G f k id : Nat}
    {tag : B256} {S : List B256}

private theorem lengthWord (hi : f+32+k < 2^256) :
    Nat.toB256 (f+32+k) - Nat.toB256 f - Bytes.toB256 [32] = Nat.toB256 k := by
  change Nat.toB256 (f+32+k) - Nat.toB256 f - Nat.toB256 32 = _
  rw [sub_eq,sub_eq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : f < 2^256),
    Nat.mod_eq_of_lt (by decide : 32 < 2^256)]
  rw [show 2^256+(f+32+k)-f = 2^256+(32+k) by omega,Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega : 32+k < 2^256),show 2^256+(32+k)-32 = 2^256+k by omega,
    ← toB256_mod,Nat.add_mod_left,toB256_mod]

/-- Shared constructor fact and stamp tail. The hash input already occupies
the last k bytes. Only the length word and free pointer are changed. -/
theorem build_finish {x y zero : B256} {hash : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+32+k) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (lo : 128 ≤ f) (hi : f+32+k < 2^256) (align : (f+32+k)%32 = 0)
    (digest : kec (M.read (f+32) k).1 = hash) (nz : hash ≠ 0) (room : S.length ≤ 32) :
    ∃ m, m.size = f+32+k ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+32+k) ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (f+32+k) :: zero :: x :: y :: tag :: S) M
        (G+50+(30+6*ceilDiv k 32)+52)) t_0334_c12 (.returned (St b (Nat.toB256 hash :: S) m G)) := by
  let a := M.write f (Nat.toB256 k).toBytes
  let m := a.write 64 (Nat.toB256 (f+32+k)).toBytes
  have asz : a.size = f+32+k := Mem.size_write_word_of_le size (by omega)
  have msz : m.size = f+32+k := Mem.size_write_word_of_le asz (by omega)
  have len : mword m f = Nat.toB256 k := by unfold mword m a; mem_simp
  have bytes : Bytes.keccak (m.read (f+32) k).1 = Nat.toB256 hash := by
    unfold m a
    rw [keccak_eq,read_write_disj (by mem_disch) (Or.inr (by mem_disch)),
      read_write_disj wf (Or.inr (by mem_disch)),digest]
  refine ⟨m,msz,by unfold m a; mem_disch,?_,?_,?_⟩
  · unfold mword m a; mem_simp
  · intro j low high
    unfold mword m a
    mem_simp
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  have fh : f < 2^256 := by omega
  have kh : k < 2^256 := by omega
  have hb : hash < 2^256 := by rw [← digest]; exact B256.toNat_lt _
  owalk 2
  refine rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 f) rfl size align (by omega) fp (by wroom) ?_
  owalk 6
  rw [lengthWord hi]
  refine rx_mstoreN (i' := f) (c := 3) (M' := a) (by rw [toNat_toB256',Nat.mod_eq_of_lt fh])
    size (by rw [memExtSize_of_le align (by omega),Nat.sub_self]) rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m) rfl asz
    (by rw [memExtSize_of_le align (by omega),Nat.sub_self]) rfl ?_
  owalk 1
  refine rx_mloadN (M := m) (i' := f) (v := Nat.toB256 k)
    (by rw [toNat_toB256',Nat.mod_eq_of_lt fh]) msz align (by omega) len (by wroom) ?_
  owalk 3
  refine rx_keccakN (i' := f+32) (sz' := k) (c := 30+6*ceilDiv k 32) ?_
    (by rw [toNat_toB256',Nat.mod_eq_of_lt kh]) msz align le_rfl rfl bytes (by wroom) ?_
  · onorm; omega
  owalk 8
  refine rx_branchTo_succ (j := 5) (g := t_02f8_c5) ?_ rfl ?_
  · onorm; omega
  owalk 5
  exact rx_ret

private def factType :=
  0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e

private def factData (M : Mem) (id : Nat) :=
  (((M.write 992 (Nat.toB256 factType).toBytes).write 1024 (Nat.toB256 0).toBytes).write
    1056 (Nat.toB256 id).toBytes)

set_option maxHeartbeats 240000
private theorem encodeFact (size : M.size = 960) (room : S.length ≤ 20) :
    SFunc.RunExact prog s (St b (Nat.toB256 992 :: Nat.toB256 id :: Nat.toB256 0 ::
      Nat.toB256 factType :: tag :: S) M (G+101)) t_0a78_c15
      (.returned (St b (Nat.toB256 1088 :: S) (factData M id) G)) := by
  owalk 3
  refine rx_mstoreN (i' := 992) (c := 10) rfl size rfl rfl ?_
  owalk 7
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_mstoreN (i' := 1024) (n := 1024) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 1056) (n := 1056) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 3
  exact rx_ret

/-- Bootstrap authority is role zero over the first profile. The three
encoded words and their length grow memory by exactly 128 bytes. -/
theorem build_fact (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 960) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 960)
    (nz : factHash 0 id ≠ 0) (room : S.length ≤ 12) (gas : 1000 ≤ G) :
    ∃ m g, g ≥ G-1000 ∧ m.size = 1088 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 1088 ∧
      Keeps M m 960 ∧ SFunc.RunExact prog s (St b (Nat.toB256 id :: Nat.toB256 0 :: tag :: S) M G)
        t_02fe_c12 (.returned (St b (Nat.toB256 (factHash 0 id) :: S) m g)) := by
  let g := G-301
  let a := factData M id
  have asz : a.size = 1088 := by
    simp only [a,factData,Mem.size_write_word_at,size]
    decide
  have free : mword a 64 = Nat.toB256 960 := by
    unfold mword a factData
    mem_simp
    exact fp
  have keep : Keeps M a 960 := by
    intro i low high
    unfold mword a factData
    mem_simp
  have digest : kec (a.read 992 96).1 = factHash 0 id := by
    unfold a factData
    simp (disch := mem_disch) only [read_96,read_write_word,read_write_disj,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,factHash,factType]
  obtain ⟨m,sz,wf',fp',preserved,finish⟩ :=
    build_finish (s := s) (b := b) (M := a) (f := 960) (k := 96) (G := g)
      (zero := 0) (x := Nat.toB256 id) (y := Nat.toB256 0) (tag := tag)
      fork asz (by unfold a factData; mem_disch) free (by decide) (by decide) (by decide)
      digest nz (by omega : S.length ≤ 32)
  refine ⟨m,g,by unfold g; omega,sz,wf',fp',keep.thenKeep preserved le_rfl,?_⟩
  have push := fork.rules_push0
  rw [show G = g+301 by unfold g; omega]
  owalk 6
  refine rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 960) rfl size
    (by decide) (by decide) fp (by wroom) ?_
  owalk 8
  onorm
  simp only [List.set]
  exact rx_callRet (j := 15) (g := t_0a78_c15) rfl
    (encodeFact (s := s) (b := b) (id := id) (G := g+150) (tag := Nat.toB256 820)
      (S := 0 :: Nat.toB256 id :: Nat.toB256 0 :: tag :: S) size (by wroom)) finish

end Blanc.Lift.Init.Member
