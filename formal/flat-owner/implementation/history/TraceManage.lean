import FlatV.TraceReceipt

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {k : Credential} {g : Local.Group}

/-- Both reset signatures leave a receipt: the release by the issuer's key and the acceptance by
the successor's key, each a leanSphincs-f verification of the compiled digest with its own
deadline. The acceptance's profile is leanSphincs-f at every state that keeps the entry's
storage and code, since its check ran on such a state. -/
theorem reset (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Reset.selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (found : Agile.row m (actor s) = some (k,g)) (old : Reset.Signer s b c m k g)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (release : Edit.LsfAt s b (Agile.ident (scheme k.key)) (keyProfile s b c k))
    (accept : ∀ u, Reset.Observed b u → Edit.LsfAt s u (cdw s 100) (profileOf c (words s u) (cdw s 100))) :
    Pins (Receipt (domain s)) (domain s) m (e.signing (Reset.action s m)) (Deadline.plain (Reset.action s m)) := by
  have auth := (Reset.reset image fresh fork sel run).1
  change Pins _ _ _ _ (.reset (Reset.consent s m) ((Reset.releaseBytes s).map UInt8.toNat)
    ((Reset.acceptBytes s).map UInt8.toNat))
  intro key msg sig need _
  cases need with
  | release source =>
    change Agile.row m (actor s) = some _ at source
    rw [found,Option.some.injEq,Prod.mk.injEq] at source
    obtain ⟨rfl,rfl⟩ := source
    obtain ⟨row',mem,f,f1,z,y,same,_,at_,⟨v⟩⟩ := auth.release
    obtain ⟨_,acc⟩ := Reset.release_payload fork auth hash old data same at_ v
    rw [← old.digest] at acc
    exact ⟨s,b,d,c,.release,rfl,image,fresh,fork,⟨run⟩,.release sel found old,verify fork release rfl acc⟩
  | accept =>
    obtain ⟨x⟩ := Reset.acceptance auth
    obtain ⟨v⟩ := x.verified
    obtain ⟨_,acc⟩ := Reset.accept_payload fork auth x hash genesis old data v
    rw [← old.digest] at acc
    exact ⟨s,b,d,c,.accept,rfl,image,fresh,fork,⟨run⟩,.accept sel found old,
      verify (k := (Reset.plan s).key) fork (accept x.row ⟨x.stor,x.code⟩) rfl acc⟩

/-- An installation leaves a receipt for the grant and, for a reusable key, for the possession
proof, both over the compiled edit digest with the grant's deadline. A deletion installs nothing.
The grant's profile is the issuer's at entry; the possession proof's is the submitted profile at
the state `o` the check ran on. -/
theorem edit (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (checked : Edit.Checked s b o)
    (sep : Edit.Separated s b) {u : Scheme}
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = Edit.historyHead)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (dst : RepAt c (words s b) m (Edit.target s) u)
    (found : Agile.row m (actor s) = some (k,g)) (reuse : Agile.kind (scheme k.key) = false)
    (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s)
    (grant : keyWord s 68 0 ≠ 0 → Edit.LsfAt s b (Agile.ident (scheme k.key)) (keyProfile s b c k))
    (possess : keyWord s 68 0 ≠ 0 → keyWord s 68 128 = 0 →
      Edit.LsfAt s o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0))) :
    Pins (Receipt (domain s)) (domain s) m (e.signing (Edit.action s d m g))
      (Deadline.plain (Edit.action s d m g)) := by
  obtain ⟨hs, ht, _⟩ := Edit.edit_bounds image fresh fork sel run
  have old := Edit.prior hash genesis head hs ht src dst found
  rw [Edit.plain_action]
  intro key stmt sig need _
  cases need with
  | issue op source =>
    change Agile.row m (actor s) = some (_,g) at source
    rw [found,Option.some.injEq,Prod.mk.injEq] at source
    obtain ⟨rfl,_⟩ := source
    have nz : keyWord s 68 0 ≠ 0 := by
      intro zero
      simp [Edit.packet,Edit.changeRequest,Edit.replacement,zero] at op
    exact ⟨s,b,d,c,.grant,rfl,image,fresh,fork,⟨run⟩,.issue sel found old bytes,
      verify fork (grant nz) rfl (Edit.grant_accepts image fresh fork sel run data hash genesis src found reuse)⟩
  | @possess _ _ _ _ v pk rights op =>
    simp only [Edit.packet,Edit.changeRequest,Local.Op.set.injEq] at op
    have eq : Edit.replacement s d = some ⟨.reusable v pk,rights⟩ := op.2.2
    have nz : keyWord s 68 0 ≠ 0 := by
      intro zero
      simp [Edit.replacement,zero] at eq
    have new : Edit.replacement s d = some (Edit.installed s d) := ite_eq_right nz
    have inst := Option.some.inj (new.symm.trans eq)
    have keyEq : (Edit.installed s d).key = .reusable v pk := congrArg Credential.key inst
    have flat : keyWord s 68 128 = 0 := by
      have form := keyEq
      rw [Edit.installed_eq image fresh fork sel nz sep run] at form
      by_contra h
      simp [Edit.rowCredential,Edit.submitted,h] at form
    have material := Edit.installed_material image fresh fork sel nz sep run
    rw [← keyEq]
    exact ⟨s,b,d,c,.possession,rfl,image,fresh,fork,⟨run⟩,.possess sel found old bytes new,
      verify fork (possess nz flat) material
        (Edit.possession_accepts image fresh fork sel run nz flat checked hash genesis)⟩

end Blanc.Lift.FlatSafeOwner.Signed
