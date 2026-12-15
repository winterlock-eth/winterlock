import FlatV.BuildFact
import FlatV.BuildState

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G ctx authority : Nat}
    {tag : B256} {S : List B256}

private def bindType :=
  0x202384909ba21247dcd5fdd05e078e71c86b7fc160060c939377e2356dd9ed02

private def bindData (M : Mem) (ctx authority : Nat) :=
  let m := M.write 2688 (Nat.toB256 bindType).toBytes
  let m := m.write 2720 (Nat.toB256 0).toBytes
  let m := m.write 2752 (Nat.toB256 ctx).toBytes
  let m := m.write 2784 (Nat.toB256 authority).toBytes
  m.write 2816 (Nat.toB256 0).toBytes

theorem build_register_hash (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2656) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2656)
    (head : mword M 2560 = Nat.toB256 ctx)
    (auth : mword M 2592 = Nat.toB256 authority) (extra : mword M 2624 = Nat.toB256 0)
    (nz : Edit.bindHash 0 ctx authority 0 ≠ 0) (room : S.length ≤ 32) :
    ∃ m, m.size = 2848 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2848 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 2560 :: Nat.toB256 0 :: tag :: S) M (G+322))
        t_0928_c22 (.returned (St b (Nat.toB256 (Edit.bindHash 0 ctx authority 0) :: S) m G)) := by
  let a := bindData M ctx authority
  have asz : a.size = 2848 := by
    simp only [a,bindData,Mem.size_write_word_at,size]
    decide
  have free : mword a 64 = Nat.toB256 2656 := by
    unfold mword a bindData
    mem_simp
    exact fp
  have digest : kec (a.read 2688 160).1 = Edit.bindHash 0 ctx authority 0 := by
    unfold a bindData
    simp (disch := mem_disch) only [read160,read_write_word,read_write_disj,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,Edit.bindHash,bindType]
  obtain ⟨m,sz,wf',fp',_,finish⟩ :=
    build_finish (s := s) (b := b) (M := a) (f := 2656) (k := 160) (G := G)
      (zero := 0) (x := Nat.toB256 2560) (y := Nat.toB256 0) (tag := tag)
      fork asz (by unfold a bindData; mem_disch) free (by decide) (by decide) (by decide)
      digest nz room
  refine ⟨m,sz,wf',fp',?_⟩
  have push := fork.rules_push0
  owalk 3
  refine rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 2656) rfl size (by decide)
    (by decide) fp (by wroom) ?_
  refine rx_push (w := Nat.toB256 bindType) (by onorm; rfl) (by wroom) ?_
  owalk 7
  refine rx_mstoreN (i' := 2688) (c := 10) rfl size rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 2720) (n := 2720) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 1
  refine rx_mloadN (i' := 2560) (v := Nat.toB256 ctx) (n := 2752)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact head) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 2752) (n := 2752) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 2
  refine rx_mloadN (i' := 2592) (v := Nat.toB256 authority) (n := 2784)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact auth) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 2784) (n := 2784) (c := 7)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 3
  refine rx_mloadN (i' := 2624) (v := Nat.toB256 0) (n := 2816)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact extra) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 2816) (n := 2816) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  exact rx_jump (j := 25) (g := t_0334_c25) rfl finish

end Blanc.Lift.Init.Member
