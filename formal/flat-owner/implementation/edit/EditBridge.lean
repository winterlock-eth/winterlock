import FlatV.EditCandidate
import FlatV.EditStamp
import FlatV.EditSurvivorModel

/-! A successful compiled edit refines an Agile edit with the two
decoded signatures. The proof constructs the post-state representation
and checks the manager on it before taking the abstract step. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}

def nextCodec (s : Sevm) (c : Codec) (m : Agile.State) (k : Credential)
    (g : Local.Group) (x : Option Credential) : Codec :=
  { c with stamp := nextStamp s c m k g x }

/-- Lookup coverage is on the old model and the proposed profile. It
does not assume the candidate succeeds or represents the new storage. -/
structure Context (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  chain : c.chain = chainOf s
  head : c.head = historyHead
  era : words s b 0 % 2^64 ≠ 0
  unique : BlankUnique s
  sep : Separated s b
  frames : ∀ r v, reads r v → Frame s b c r v
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : ∃ v, reads (actor s) v
  dest : ∃ v, reads (target s) v
  hint : ∃ v, reads (survivor s) v
  issuer : ∀ a h, Agile.row m (actor s) = some (a,h) → reads (actor s) (scheme a.key)
  proposed : keyWord s 68 0 ≠ 0 → reads (target s) (scheme (installed s d).key)
  other : survivor s ≠ target s → ∀ a h, Agile.row m (survivor s) = some (a,h) →
    reads (survivor s) (scheme a.key)
  stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0
  checks : ∀ a h, Agile.row m (actor s) = some (a,h) → Checks s b d c m e a h
  environment : ∀ i : Inspection s d (survivor s), ProfileEnvironment c e i

theorem Context.covers (ctx : Context s b d c m e reads) {a : Credential} {h : Local.Group}
    (found : Agile.row (updated s d m g) (survivor s) = some (a,h)) :
    reads (survivor s) (scheme a.key) := by
  by_cases same : survivor s = target s
  · rw [same,updated_target] at found
    by_cases zero : keyWord s 68 0 = 0
    · simp [replacement,zero] at found
    simp only [replacement,ite_eq_right zero,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
    rw [same,← found.1]
    exact ctx.proposed zero
  rw [updated_other same] at found
  exact ctx.other same a h found

theorem edit_rep (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads) (old : Prior s b c m k g) :
    Rep (nextCodec s c m k g (replacement s d)) reads (words s d) (updated s d m g) := by
  have bytes := key_bytes image fresh fork sel ctx.sep.apart run ctx.unique
  have head := old.head_eq ctx.head bytes
  have bind := stamp_bind image fresh fork sel ctx.sep.apart run old ctx.head bytes
  have install := edit_target image fresh fork sel ctx.sep run ctx.hash ctx.chain ctx.era bind
  have effect := edit_head image fresh fork sel ctx.sep run
  intro r v read
  exact preserve_edit (ctx.pre r v read) effect ctx.hash (ctx.frames r v read)
    head (fun ne _ _ _ => stamp_stable ne) install

theorem edit_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      keyBytes (replacement s d) = editKeyBytes s ∧
      Agile.step e (domain s) m (action s d m g) (survivor s) = some (updated s d m g) ∧
      Rep (nextCodec s c m k g (replacement s d)) reads (words s d) (updated s d m g) ∧
      Agile.manager e (updated s d m g) (survivor s) = true := by
  obtain ⟨_,src⟩ := ctx.source
  obtain ⟨_,dst⟩ := ctx.dest
  obtain ⟨k,g,found⟩ := issuer_found image fresh fork sel run ctx.hash (ctx.pre _ _ src)
  have issuer := ctx.pre _ _ (ctx.issuer k g found)
  have targetRep := ctx.pre _ _ dst
  have old := prior ctx.hash ctx.head issuer targetRep found
  obtain ⟨_,history⟩ := ctx.history
  have valid := Agile.registered history (actor s).group (actor s).id k g found
  obtain ⟨reusable,candidate⟩ := candidate_eq image fresh fork sel ctx.sep.apart run ctx.hash ctx.chain issuer
    targetRep (fun nz => ctx.pre _ _ (ctx.proposed nz)) found valid ctx.stamps ctx.unique old (ctx.checks k g found)
  have rep := edit_rep image fresh fork sel run ctx old
  have mgr := edit_survivor_model (c := nextCodec s c m k g (replacement s d)) (e := e)
    image fresh fork sel ctx.sep.apart run ctx.hash rep
    (fun _ _ h => ctx.covers h) ctx.hint ctx.history (by
      intro i
      have env := ctx.environment i
      exact ⟨env.registered,env.digest,env.observe⟩)
  refine ⟨k,g,found,reusable,key_bytes image fresh fork sel ctx.sep.apart run ctx.unique,?_,rep,mgr⟩
  rw [Agile.step,candidate]
  simp [Option.filter,mgr]

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.key_bytes
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Prior.digest_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Prior.head_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.stamp_bind
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_permission_model
#print axioms Blanc.Lift.FlatSafeOwner.Edit.issuer_reusable
#print axioms Blanc.Lift.FlatSafeOwner.Edit.candidate_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_survivor_model
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rep
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_bridge
