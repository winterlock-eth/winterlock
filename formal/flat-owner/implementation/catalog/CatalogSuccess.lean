import FlatV.CatalogApply
import FlatV.CatalogEntry
import FlatV.CatalogBegin
import FlatV.CatalogAuthorize
import FlatV.ConfigProof
import FlatV.LiveFront

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {G : Nat}

/-- All storage, profile and verifier premises refer to the entry state. -/
structure Ready (s : Sevm) (b : Devm) (check : ApprovalRule := Approval) : Prop where
  change : Change s b (Config.targetId s)
  issuer : CanManage s b (cdw s 4)
  clear : words s b (mapSlot (Config.targetId s) 6)%256=0
  flag : cdw s 228 ≤ 1
  cap : (Edit.sliceLen s 260).toNat ≤ 32768
  approval : check s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
    0 (stored s b (cdw s 4)).height (Nat.toB256 (Config.configHash s (words s b) (Config.targetId s)))
    (Edit.slicePtr s 260) (Edit.sliceLen s 260)

theorem body (fork : CoveredFork s.benvStat.fork) (ready : Ready s b) (gas : 3660000 ≤ G) :
    ∃ u N g, SFunc.RunExact prog s (St b (Config.args s ++ [Nat.toB256 433,Nat.toB256 Config.selector])
      startMem G) t_04fd_c85 (.returned (St u [Nat.toB256 Config.selector] N (g+1))) := by
  let S := [Nat.toB256 Config.selector]
  let ok := ready.change
  suffices Reaches prog s (St b (Config.args s ++ Nat.toB256 433 :: S) startMem G)
      t_04fd_c85 (CommitDone S G 3655000) by
    obtain ⟨_,⟨u,N,g,paid,rfl⟩,run⟩ := this
    refine ⟨u,N,g-1,?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ g)]
  refine begin fork startSize startRoom ready.issuer ok.lower ok.limit ok.adapter ok.dep
    ok.bit ready.clear (by decide) (by omega) ?_
  intro c m h st cost size room
  refine authorize fork room size (ready.issuer.same st) ready.flag ready.cap ?_
    (by decide) (by omega) ?_
  · have eq := (unchanged st).words_eq s
    have accept := ready.approval
    unfold Approval stored evmProfile at accept ⊢
    rw [eq]
    exact Accepts.same accept st
  intro u n g f pr paid space lo hi al high af
  obtain ⟨_,⟨v,N,j,spent,rfl⟩,run⟩ :=
    applyChange (G:=g) (S:=S) (tag:=Nat.toB256 433) fork space lo hi al high af
      (ok.preserved (pr.before st)) ready.flag (by decide) (by omega)
  exact ⟨_,⟨v,N,j,by omega,rfl⟩,run⟩

/-- Sufficient frame gas for either branch, including the verifier stipend.
The surviving manager is rechecked against the resulting storage. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Config.selector) (off : cdw s 260 = 320)
    (fits : 356 + cdw s 324 ≤ s.data.length) (ready : Ready s b) (gas : 3700000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Config.Authorized s b ∧ Config.Effect s b post ∧
      Manager s post (Nat.toB256 (cdw s 292)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post,⟨run⟩,unique⟩ := entry image fresh fork value sel off fits ready.change.limit
    ready.issuer.width ready.flag ready.change.manager.width (by omega) fun _ _ =>
      body fork ready (by omega)
  obtain ⟨auth,effect,mgr⟩ := Config.configure image fresh fork sel run
  exact ⟨post,⟨run⟩,auth,effect,mgr,unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
