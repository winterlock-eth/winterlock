import FlatV.UpdatePlace
import FlatV.UpdateValidDispatch
import FlatV.CatalogApply

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G : Nat} {tag empty : B256}
    {S : List B256}

/-- A reusable replacement accepts its own installation. The one-time
branch instead requires an empty possession slice. -/
structure Enrollment (s : Sevm) (b : Devm) (check : ApprovalRule := Approval) : Prop where
  enabled : Enabled s b (cdw s 68)
  material : cdw s 100 ≠ 0
  nonzero : 0 < cdw s 228
  rights : cdw s 228 ≤ 32
  kind : EnrollmentKind s b 68
  none : cdw s 196 ≠ 0 → Edit.sliceLen s 292 = 0
  accept : cdw s 196 = 0 →
    check s b (cdw s 68) (cdw s 100) 0 0
      (Nat.toB256 (Edit.editHash s (words s b) 1)) (Edit.slicePtr s 292) (Edit.sliceLen s 292) ∧
    Edit.factHash 2 (cdw s 68) ≠ 0
  place : Place s b (if cdw s 196 = 0 then Edit.factHash 2 (cdw s 68) else 0)

theorem enroll (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (pr : Preserves b u) (room : Room M f 100000) (lo : f ≤ M.size)
    (upper : M.size ≤ f+63) (al : M.size%32=0) (inside : 768 ≤ f) (hi : f ≤ 40000)
    (af : (f+28)%32=0) (ptr : mword M 448 = Nat.toB256 576)
    (prior : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (lower : 260 ≤ s.data.length) (limit : s.data.length < 2^64)
    (fresh : FreshRow s b (cdw s 4)) (ht : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (cap : (Edit.sliceLen s 292).toNat ≤ 32768) (ok : Enrollment s b)
    (stack : S.length≤2) (gas : 4000000 ≤ G) :
    Reaches prog s (St u (empty :: Nat.toB256 448 :: (args s ++ tag :: S)) M G)
      t_0f9b_c65 (CommitDone S G 4000000) := by
  have sp : Room M f (192+100000) := ⟨room.wf,room.free,room.low,by omega⟩
  have kind : EnrollmentKind s u 68 := by
    have eq : sto u s.currentTarget = sto b s.currentTarget := pr.words_eq s
    unfold EnrollmentKind oneTimeByte
    rw [eq]
    exact ok.kind
  refine candidate fork sp (by omega) upper al (by omega) af (by decide)
    fields (ok.enabled.preserved pr) ok.material ok.nonzero ok.rights kind ok.none stack
    (by omega) ?_
  intro c m g paid st sz rm kept
  have frame := pr.trans (Catalog.unchanged st)
  have pl := ok.place
  by_cases reusable : cdw s 196 = 0
  · rw [ite_eq_left reusable] at pl ⊢
    obtain ⟨accept,nz⟩ := ok.accept reusable
    refine possession fork frame rm sz (by omega) (by omega) lower limit fresh ht fields
      reusable ok.enabled cap accept nz stack (by omega) ?_
    intro d n h j next cost space size low top align keep
    have keep' := kept.thenKeep keep (by omega)
    obtain ⟨v,N,k,spent,run⟩ := place (G:=h) (empty:=empty) (tag:=tag) (S:=S)
      fork write next space size top align (by decide) (by omega)
      ((keep' 448 (by decide) (by omega)).trans ptr)
      ((keep' 480 (by decide) (by omega)).trans prior)
      ((keep' 576 (by decide) (by omega)).trans id)
      lower limit fresh.width ht fields pl stack (by omega)
    exact ⟨_,⟨v,N,k,by omega,rfl⟩,run⟩
  rw [ite_eq_right reusable] at pl ⊢
  obtain ⟨v,N,k,spent,run⟩ := place (G:=g) (empty:=empty) (tag:=tag) (S:=S)
    fork write frame rm sz (by omega) (by omega) (by decide) (by omega)
    ((kept 448 (by decide) (by omega)).trans ptr)
    ((kept 480 (by decide) (by omega)).trans prior)
    ((kept 576 (by decide) (by omega)).trans id)
    lower limit fresh.width ht fields pl stack (by omega)
  exact ⟨_,⟨v,N,k,by omega,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
