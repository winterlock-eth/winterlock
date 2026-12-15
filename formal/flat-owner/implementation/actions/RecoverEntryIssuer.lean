import FlatV.LiveApprove
import FlatV.LiveDigestRow
import FlatV.LiveFront

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G : Nat} {tag word ptr len : B256}
    {S : List B256}

theorem freshSame (h : FreshRow s b (cdw s 4)) (same : u.state = b.state) :
    FreshRow s u (cdw s 4) ∧ words s u = words s b := by
  have pre : Preserves b u :=
    Preserves.before (u:=u) ⟨fun _ => rfl,fun _ _ => rfl⟩ same
  have eq := pre.words_eq s
  refine ⟨⟨h.width,?_,?_⟩,eq⟩
  · unfold stored
    rw [eq]
    exact h.era
  · unfold stored
    rw [eq]
    exact h.epoch

/-- Verify a role-zero issuer proof, retaining the already allocated
head, issuer and credential words for the post-approval path. -/
theorem approveIssuer (fork : CoveredFork s.benvStat.fork) (same : u.state = b.state)
    (lo : 768 ≤ f) (hi : f ≤ 4000) (size : M.size = f) (al : f%32=0)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (material : mword M 608 = Nat.toB256 (stored s b (cdw s 4)).material)
    (height : mword M 704 = Nat.toB256 (stored s b (cdw s 4)).height)
    (enabled : Enabled s b (stored s b (cdw s 4)).id)
    (cap : len.toNat ≤ 32768)
    (accept : Approval s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
      0 (stored s b (cdw s 4)).height word ptr len)
    (stack : S.length ≤ 32) (gas : 3170000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g j : Nat), Preserves b c ∧ G ≤ g+3070000 ∧ Room m j 100000 ∧
      j ≤ m.size ∧ m.size ≤ j+63 ∧ m.size%32=0 ∧ 768 ≤ j ∧ j ≤ 40000 ∧ (j+28)%32=0 ∧
      Keeps M m f ∧ SFunc.RunExact prog s (St u
        (len :: ptr :: Nat.toB256 0 :: word :: Nat.toB256 576 :: tag :: S) M G)
        t_1459_c92 (.returned (St c S m g)) := by
  obtain ⟨_,⟨c,m,g,j,pr,cost,r,lower,align,inside,a,limit,extra,rfl⟩,approved⟩ :=
    approve (G:=G) (k:=576) (f:=f) (idx:=0) (tag:=tag) (S:=S)
      fork same (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      wf fp id material height enabled accept cap (by decide)
      (Nat.mod_lt _ (by decide : 0 < 256)) stack gas
  obtain ⟨_,_,_,_,keep⟩ := verifier_frame (f:=f) (n:=0)
    ⟨wf,fp,by omega,by unfold abiSpace; omega⟩ fork (_root_.Blanc.Lift.Init.Member.erase_exact approved)
  exact ⟨c,m,g,j,pr,cost,r,inside,extra,a,by omega,by omega,by omega,keep,approved⟩

end Blanc.Lift.FlatSafeOwner.Live
