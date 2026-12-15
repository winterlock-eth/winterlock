import FlatV.TraceReceipt

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group}

theorem reset (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Reset.selector)
    (run : Exec 0 s b (.ok d)) (found : Agile.row m (actor s) = some (k,g))
    (old : Reset.Signer s b c m k g)
    (release : Pinned s b (Edit.issuerKey s b).id) (accept : Pinned s b (Reset.rootKey s).id) :
    Pins (Receipt (domain s)) (domain s) m e (Reset.action s m) := by
  obtain ⟨rel,acc⟩ := Reset.reset_lsf image fresh fork sel run old.height
  intro key msg sig need _
  cases need with
  | release source =>
    change Agile.row m (actor s) = some _ at source
    rw [found,Option.some.injEq,Prod.mk.injEq] at source
    obtain ⟨rfl,rfl⟩ := source
    exact ⟨s,b,d,c,.release,rfl,image,fresh,fork,⟨run⟩,.release sel found old,verify old.material release rel⟩
  | accept =>
    exact ⟨s,b,d,c,.accept,rfl,image,fresh,fork,⟨run⟩,.accept sel found old,
      verify (key := (Reset.plan s).key) rfl accept acc⟩

theorem edit (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector) (apart : Edit.Apart s)
    (run : Exec 0 s b (.ok d)) (found : Agile.row m (actor s) = some (k,g))
    (old : Edit.Prior s b c m k g) (reuse : Agile.kind (scheme k.key) = false)
    (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s)
    (grant : Pinned s b (Edit.issuerKey s b).id)
    (possess : keyWord s 68 0 ≠ 0 → oneTimeByte s b (keyWord s 68 0) = 0 →
      Pinned s b (Edit.proposedKey s).id) :
    Pins (Receipt (domain s)) (domain s) m e (Edit.action s d m g) := by
  intro key msg sig need _
  cases need with
  | issue _ source =>
    change Agile.row m (actor s) = some (_,g) at source
    rw [found,Option.some.injEq,Prod.mk.injEq] at source
    obtain ⟨rfl,_⟩ := source
    have yes := Edit.grant_lsf image fresh fork sel (old.reusable reuse) run
    exact ⟨s,b,d,c,.grant,rfl,image,fresh,fork,⟨run⟩,.issue sel found old bytes,
      verify (a := Edit.issuerKey s b) (field := 260) old.material grant yes⟩
  | @possess _ _ _ _ v pk rights op =>
    simp only [Edit.packet,Edit.changeRequest,Local.Op.set.injEq] at op
    have eq : Edit.replacement s d = some ⟨.reusable v pk,rights⟩ := op.2.2
    have nz : keyWord s 68 0 ≠ 0 := by
      intro zero
      simp [Edit.replacement,zero] at eq
    have new : Edit.replacement s d = some (Edit.installed s d) := ite_eq_right nz
    have inst := Option.some.inj (new.symm.trans eq)
    have keyEq : (Edit.installed s d).key = .reusable v pk := congrArg Credential.key inst
    obtain ⟨stored,_,kind,_⟩ := Edit.edit_credential image fresh fork sel apart nz run
    have flag : oneTimeByte s b (keyWord s 68 0) = 0 := by
      have reuse : Agile.kind (scheme (Edit.installed s d).key) = false := by rw [keyEq]; rfl
      simpa using kind.symm.trans reuse
    have yes := Edit.possession_lsf image fresh fork sel nz flag run
    have material : (Edit.proposedKey s).material = keyMaterial (Edit.installed s d).key := by
      rw [← Edit.installed_signing stored]; rfl
    rw [← keyEq]
    exact ⟨s,b,d,c,.possession,rfl,image,fresh,fork,⟨run⟩,.possess sel found old bytes new,
      verify (a := Edit.proposedKey s) (field := 292) material (possess nz flag) yes⟩
end Blanc.Lift.FlatSafeOwner.Signed
