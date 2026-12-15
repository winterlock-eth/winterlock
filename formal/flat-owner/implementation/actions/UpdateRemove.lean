import FlatV.UpdateDelete
import FlatV.UpdateOpening

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G : Nat} {tag : B256}
    {S : List B256}

structure Removal (s : Sevm) (b : Devm) : Prop where
  occupied : Nat.toB256 (Edit.lookup s b 36).stamp ≠ 0
  blank : Edit.editKeyBytes s = List.replicate 192 0
  none : Edit.sliceLen s 292 = 0
  count : Edit.countAt (cdw s 36) (words s b) < 2^64
  mgr : CanManage s b (cdw s 324)
  safe : SafeOther s b (cdw s 36) (cdw s 324)

/-- The digest comparison is derived from the blank input. There is no
collision assumption in this direction. The final hint can be a sibling. -/
theorem remove (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (pr : Preserves b u) (room : Room M f 100000) (lo : f ≤ M.size)
    (upper : M.size ≤ f+63) (al : M.size%32=0) (hi : f ≤ 40000) (af : (f+28)%32=0)
    (lower : 260 ≤ s.data.length) (limit : s.data.length < 2^64)
    (ht : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (ok : Removal s b) (stack : S.length≤2) (gas : 390000 ≤ G) :
    Reaches prog s (St u ((Nat.toB256 (Edit.lookup s b 36).stamp =? 0) :: Nat.toB256 448 ::
      (args s ++ tag :: S)) M G) t_0d38_c61 (CommitDone S G 390000) := by
  have high := room.high
  have mem : Room M f (640+(192+(576+managerSpace))) :=
    ⟨room.wf,room.free,room.low,by unfold managerSpace; omega⟩
  rw [show (Nat.toB256 (Edit.lookup s b 36).stamp =? 0) = 0 by simp [B256.eqCheck,ok.occupied]]
  refine deleteGuard fork mem lo upper al hi af fields ok.blank ok.none stack (by omega) ?_
  intro m g paid size sp
  have count : Edit.countAt (cdw s 36) (words s u) < 2^64 := by rw [pr.words_eq]; exact ok.count
  obtain ⟨_,⟨c,N,h,cost,rfl⟩,run⟩ :=
    clear (G:=g) (blank:=Nat.toB256 f) (issuer:=Nat.toB256 448) (tag:=tag) (S:=S)
      fork write sp size (by omega) (by omega) lower limit ht fields count
      (ok.mgr.preserved pr) (ok.safe.preserved pr) stack (by omega)
  exact ⟨_,⟨c,N,h,by omega,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
