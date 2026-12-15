import FlatV.GuardBinding

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {s : Sevm} {plans : Nat → Nat} {j : External.Journal} {m : Agile.State}
    {d : Agile.Domain} {p : Reconcile.Plan} {opening : Stamp.Opening}
    {heads : Stamp.Heads} {e : Agile.Env} {a : Agile.Approval} {request : Agile.Demand}
    {r : External.Report} {cap limit : Nat} {allow : Allow} {profile stamp : Word}
    {bs : Bytes} {filter : Agile.Filter} {pol : Agile.Policies}

/-- Current-only policy checks precisely the transaction fact. No
historical opening, stored-stamp premise or archive is required. -/
theorem current_reference
    (live : External.inspect e d (External.erase m) request a = some r)
    (tx : r.use = .transaction) (id : profile.val = Agile.ident r.profile)
    (policy : pol r.account = some filter) (mode : filter.mode = .current)
    (today : Agrees allow filter (.transaction,r.profile))
    (yes : preview allow 0 profile stamp bs = some true) :
    bs = [] ∧ External.reference pol .sequential e d m request a = true := by
  obtain ⟨_,enabled,empty⟩ := current_iff.mp yes
  rw [id] at enabled
  have required := today.2.symm.trans enabled
  have protocol : Boundary.compatible .sequential r.profile = true := by cases r.profile <;> rfl
  exact ⟨empty,by simp [External.reference,live,External.test,policy,protocol,tx,required,mode]⟩

/-- The ceiling of twice the link budget suffices for the reference fact
limit. A smaller fact budget can use the exact list returned by authenticated. -/
theorem history_reference (positive : 0 < cap)
    (run : External.History d p m j) (live : External.inspect e d (External.erase m) request a = some r)
    (tx : r.use = .transaction) (id : profile.val = Agile.ident r.profile)
    (policy : pol r.account = some filter) (mode : filter.mode = .history limit)
    (budget : 2*cap ≤ limit)
    (today : Agrees allow filter (.transaction,r.profile))
    (past : ∀ path, m.ledger.paths a.group a.q.id = some path →
      ∀ f ∈ path, Agrees allow filter f)
    (stored : stamp = Stamp.replay (Edit.mix s plans) heads j (some r.atRow))
    (safe : ∀ xs, Stamp.Chain j heads (some r.atRow) xs →
      Safe (xs.map (link s plans)) cap bs)
    (yes : preview allow cap profile stamp bs = some true) :
    External.reference pol .sequential e d m request a = true ∧
    ∃ xs, Stamp.Chain j heads (some r.atRow) xs ∧
      bs = encode (xs.map (link s plans)).reverse ∧ xs.length ≤ cap ∧
      m.ledger.paths a.group a.q.id = some (Stamp.facts xs) ∧
      (Stamp.facts xs).length ≤ 2*xs.length ∧ (Stamp.facts xs).all filter.allow = true := by
  obtain ⟨xs,chain,path⟩ := Stamp.live heads run live
  have shape := shapes run chain
  have eq := stored.trans (Stamp.stored (Stamp.consistent (Edit.mix s plans) heads run) chain)
  obtain ⟨bytes,size,approved,_⟩ := authenticated positive yes shape eq (safe _ chain)
  rw [agrees_all shape (past _ path)] at approved
  have bound := (count shape).2
  have fits : (Stamp.facts xs).length ≤ limit := by omega
  have enabled := ((history_iff positive).mp yes).2.1
  rw [id] at enabled
  have required := today.2.symm.trans enabled
  have protocol : Boundary.compatible .sequential r.profile = true := by cases r.profile <;> rfl
  refine ⟨?_,xs,chain,bytes,size,path,bound,approved⟩
  simp [External.reference,live,External.test,policy,protocol,tx,required,mode,path,
    External.pastAllowed,fits,approved]

/-- Conversely an available, allowed opening within the link cap passes
when each registration hash is nonzero. No collision premise is needed. -/
theorem complete (positive : 0 < cap) (shape : Shapes opening)
    (size : opening.length ≤ cap) (nonempty : opening ≠ [])
    (stored : stamp = Stamp.digest (Edit.mix s plans) opening)
    (tx : fact 5 profile.val ≠ 0) (enabled : allow (fact 5 profile.val) = true)
    (past : ∀ f ∈ Stamp.facts opening, Agrees allow filter f)
    (approved : (Stamp.facts opening).all filter.allow = true)
    (nonzero : Nonzero 0 (opening.map (link s plans)).reverse) :
    preview allow cap profile stamp (encode (opening.map (link s plans)).reverse) = some true := by
  refine (history_iff positive).mpr ⟨tx,enabled,_,rfl,by simpa using size,by simpa using nonempty,
    ?_,nonzero,?_⟩
  · rw [List.all_reverse,agrees_all shape past,approved]
  · rw [oldest,digest_eq shape,stored]

end Blanc.Lift.FlatSafeOwner.Guard
