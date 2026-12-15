import FlatV.UpdateRemove
import FlatV.UpdateEnroll
import FlatV.UpdateEntryGrant

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G : Nat} {tag : B256}
    {S : List B256}

/-- Authorization and branch conditions on the input state. The installation
case includes both self-rotation and grants to other rows. -/
structure Prepared (s : Sevm) (b : Devm) (check : ApprovalRule := Approval) : Prop where
  write : s.isStatic=false
  head : 356 ≤ s.data.length
  first : SliceFits s 260
  second : SliceFits s 292
  limit : s.data.length < 2^64
  issuer : FreshRow s b (cdw s 4)
  enabled : Enabled s b (stored s b (cdw s 4)).id
  target : cdw s 36 < 2^128
  hint : cdw s 324 < 2^128
  fields : Edit.Fits s 68
  allow : Edit.Allowed s b
  grant : check s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
    0 (stored s b (cdw s 4)).height (Nat.toB256 (Edit.editHash s (words s b) 0))
    (Edit.slicePtr s 260) (Edit.sliceLen s 260)
  change : if cdw s 68 = 0 then Removal s b else Enrollment s b check

theorem action (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b)
    (pr : Preserves b u) (room : Room M f 100000) (lo : f ≤ M.size)
    (upper : M.size ≤ f+63) (al : M.size%32=0) (inside : 768 ≤ f) (hi : f ≤ 40000)
    (af : (f+28)%32=0) (ptr : mword M 448 = Nat.toB256 576)
    (prior : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (stack : S.length≤2) (gas : 4000100 ≤ G) :
    Reaches prog s (St u ((Nat.toB256 (Edit.lookup s b 36).stamp =? 0) :: Nat.toB256 448 ::
      (args s ++ tag :: S)) M G) t_0d2f_c61 (CommitDone S G 4000100) := by
  have push := fork.rules_push0
  have lower : 260 ≤ s.data.length := le_trans (by decide) ok.head
  have branch := ok.change
  simp only [args,List.cons_append,List.nil_append]
  rw [show G = G-25+25 by omega]
  fwalk 6
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 68 < 2^256)]
  by_cases zero : cdw s 68 = 0
  · rw [ite_eq_left zero] at branch
    rw [zero]
    fby rx_bz (by decide)
    obtain ⟨_,⟨c,m,h,cost,rfl⟩,run⟩ := remove (G:=G-25) (tag:=tag) (S:=S)
      fork ok.write pr room lo upper al hi af lower ok.limit ok.target ok.fields
      branch stack (by omega)
    exact ⟨_,⟨c,m,h,by omega,rfl⟩,run⟩
  rw [ite_eq_right zero] at branch
  fby rx_bs (by onorm; have h := cdw_lt s 68; omega)
  obtain ⟨_,⟨c,m,h,cost,rfl⟩,run⟩ := enroll (G:=G-25) (tag:=tag) (S:=S)
    (empty:=Nat.toB256 (Edit.lookup s b 36).stamp =? 0) fork ok.write pr room lo upper al
    inside hi af ptr prior id lower ok.limit ok.issuer ok.target ok.fields ok.second.cap
    branch stack (by omega)
  exact ⟨_,⟨c,m,h,by omega,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
