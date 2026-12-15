import FlatV.LiveDigestPack
import FlatV.LiveRowWrite
import FlatV.EditFact

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n r id G pad : Nat} {tag : B256}
    {S : List B256}

def formatWord : Nat := 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e

theorem factPack (room : Room M f (128+n))
    (near : f ≤ M.size+32) (upper : M.size ≤ f+63) (al : M.size%32=0)
    (hi : f+128 ≤ 81920) (af : (f+pad)%32=0) (small : pad<32)
    (valid : r < 7) (stack : S.length ≤ 40) (gas : 1600 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+1600 ∧ m.size=f+128+pad ∧ Room m f (128+n) ∧
      Keeps M m f ∧ kec (m.read (f+32) 96).1 = factHash r id ∧ SFunc.RunExact prog s
        (St b (Nat.toB256 (f+32) :: Nat.toB256 id :: Nat.toB256 r :: Nat.toB256 formatWord ::
          tag :: S) M G) t_35e1_c142 (.returned (St b (Nat.toB256 (f+128) :: S) m g)) := by
  let P := fun o => ∃ (m : Mem) (g : Nat), G ≤ g+1600 ∧ m.size=f+128+pad ∧ Room m f (128+n) ∧
    Keeps M m f ∧ kec (m.read (f+32) 96).1 = factHash r id ∧
    o = Outcome.returned (St b (Nat.toB256 (f+128) :: S) m g)
  suffices Reaches prog s (St b (Nat.toB256 (f+32) :: Nat.toB256 id :: Nat.toB256 r ::
      Nat.toB256 formatWord :: tag :: S) M G) t_35e1_c142 P by
    obtain ⟨_,⟨m,g,cost,sz,rm,keep,eq,rfl⟩,run⟩ := this
    exact ⟨m,g,cost,sz,rm,keep,eq,run⟩
  obtain ⟨wf,fp,low,limit⟩ := room
  have size := @Eq.refl _ M.size
  fpay 20
  fwalk 3
  rowMove size -> sz1 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 90
  fwalk 6
  fby rx_callRet rfl (role valid (by wroom))
  fwalk 7
  rowMove sz1 -> sz2 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 20
  fwalk 2
  rowMove sz2 -> sz3 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 16
  rename_i h cost
  fwalk 3
  refine ⟨_,?_,rx_ret⟩
  onorm
  refine ⟨_,h,by omega,sz3,⟨by mem_disch,?_,low,limit⟩,?_,?_,?_⟩
  · mem_simp
    exact fp
  · intro j l h
    unfold mword
    mem_simp
  · simp (disch := mem_disch) only [read_96,read_write_word,read_write_disj,
      Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,factHash,formatWord]
  · rfl

end Blanc.Lift.FlatSafeOwner.Live.Update
