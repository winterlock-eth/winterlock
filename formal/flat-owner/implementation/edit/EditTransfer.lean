import FlatV.EditCopy
import FlatV.EditRelay
import FlatV.EditLocate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Bytes from the last calldata copy through the row allocation. -/
def writeSpace := 192 + (128 + (576 + 160 + 192 + 96 + 192 + 128))

theorem Stored.transport {post : Devm} {slot off : Nat} (h : Stored s d slot off)
    (same : post.getStor = d.getStor) : Stored s post slot off := by
  have eq : row s post slot = row s d slot := by
    funext i
    exact sto_of_stor (congrFun same) _ _
  constructor <;> rw [eq]
  · exact h.id
  · exact h.material
  · exact h.account
  · exact h.first
  · exact h.depth
  · exact h.mask

theorem transfer {x y z a b1 c e f : B256} (fork : CoveredFork s.benvStat.fork)
    (bound : cdw s 36 < 2^128) (free : Space M writeSpace)
    (p : SFunc.RunCut prog s [] (St b (x :: y :: z :: a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0f76_c15 (.done (.returned d))) :
    Stored s d (mapSlot (cdw s 36) 3) 68 := by
  ow at p
  onorm at p
  obtain ⟨_,_,a1,p⟩ := call (k := 96) (by decide) rfl p
  obtain ⟨ptr,room⟩ := free
  obtain ⟨m,_,rfl,size,key⟩ := copy (n := 1472) room.free a1
  obtain ⟨fields,⟨wf,fp,lo,hi⟩,_⟩ := key room
  ow at p
  obtain ⟨d1,Y,_,_,len,⟨_,fact⟩,p⟩ := skip (k := 99) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨x1,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.nil_append] at p
  ow at p
  obtain ⟨_,after,a2,p⟩ := call (k := 100) (by decide) rfl p
  onorm at a2
  obtain ⟨t,mem,path⟩ := Routes.trace fork (by decide +kernel : Routes.safe t_0fa3_c15 = true) p.uncut
  rw [show Routes.scan t_0fa3_c15 = [[Routes.Event.manager]] by decide +kernel] at mem
  simp only [List.mem_singleton] at mem
  subst t
  have same := path.readOnly (by decide)
  have grantRun := grant (f := ptr+192) (n := 1344) (run := fact)
  obtain ⟨free',keep⟩ := grantRun ⟨by mem_disch,fp,lo,hi⟩
  obtain ⟨_,_,_,_,_,_,_,space,k,writer⟩ := relay fork free' (target := cdw s 36) (ptr := ptr) a2
  have moved := fields.transport (keep.thenKeep k (by omega)) room.low le_rfl
  exact (install fork space room.low (by omega) bound moved size writer).transport same

end Blanc.Lift.FlatSafeOwner.Edit
