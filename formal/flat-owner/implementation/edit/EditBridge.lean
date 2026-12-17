import FlatV.EditCandidate

/-! A successful compiled edit refines a deadline-model edit at the block's time, with the grant's
deadline and both proofs. The proof builds the post-state representation and checks the manager
on it before taking the step. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}

/-- What the bridge needs of a model state, codec and oracle that represent the entry state.
Lookup coverage is on the old model and the proposed profile; the step's success is not assumed.
`o` is the state the submitted profile was checked at (`Checked`). -/
structure Context (s : Sevm) (b d o : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  chain : c.chain = chainOf s
  head : c.head = historyHead
  genesis : GenesisOf s b c
  unique : BlankUnique s
  sep : Separated s b
  frames : ∀ r v, reads r v → Frame s b r v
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
  grantEnv : GrantEnvironment s b c e.votes
  newEnv : keyWord s 68 0 ≠ 0 → NewEnvironment s o c e.votes
  environment : ∀ i : Inspection s d (survivor s), ProfileEnvironment c e.votes i
  grant : ∀ a h, Agile.row m (actor s) = some (a,h) → Agile.kind (scheme a.key) = false →
    GrantSound s b d c m e a h
  possession : ∀ a h, Agile.row m (actor s) = some (a,h) → keyWord s 68 0 ≠ 0 →
    Agile.kind (scheme (installed s d).key) = false → PossessionSound s o d c m e h

theorem Context.covers (ctx : Context s b d o c m e reads) {a : Credential} {h : Local.Group}
    (found : Agile.row (updated s d m g) (survivor s) = some (a,h)) :
    reads (survivor s) (scheme a.key) := by
  by_cases same : survivor s = target s
  · rw [same, updated_target] at found
    by_cases zero : keyWord s 68 0 = 0
    · simp [replacement, zero] at found
    simp only [replacement, ite_eq_right zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
    rw [same, ← found.1]
    exact ctx.proposed zero
  rw [updated_other same] at found
  exact ctx.other same a h found

/-- The post-state represents the updated model state under the next codec. -/
theorem edit_rep (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d o c m e reads)
    (row : Agile.row m (actor s) = some (k,g)) :
    Rep (nextCodec s c m k g (replacement s d)) reads (words s d) (updated s d m g) := by
  obtain ⟨_, ht, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨_, dst⟩ := ctx.dest
  have src := ctx.pre _ _ (ctx.issuer k g row)
  have bytes := key_bytes image fresh fork sel ctx.sep.apart ctx.unique run
  have written := edit_target (l := (updated s d m g).ledger) image fresh fork sel ctx.sep run ctx.hash ctx.chain
    ctx.genesis ctx.head src (ctx.pre _ _ dst) row
  have effect := edit_head image fresh fork sel ctx.sep run
  intro r v read
  exact preserve_edit ctx.hash ctx.genesis ctx.head ht effect bytes written (ctx.pre r v read) (ctx.frames r v read)

/-- The step for a given checked state `o` (`Checked`, from `edit_checked`). -/
theorem edit_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (checked : Checked s b o)
    (ctx : Context s b d o c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      keyBytes (replacement s d) = editKeyBytes s ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s d m g) (survivor s) =
        some (updated s d m g) ∧
      Rep (nextCodec s c m k g (replacement s d)) reads (words s d) (updated s d m g) ∧
      Agile.manager e.votes (updated s d m g) (survivor s) = true := by
  obtain ⟨_, src⟩ := ctx.source
  obtain ⟨_, dst⟩ := ctx.dest
  obtain ⟨k, g, found⟩ := issuer_found image fresh fork sel run ctx.hash ctx.genesis (ctx.pre _ _ src)
  have issuer := ctx.pre _ _ (ctx.issuer k g found)
  obtain ⟨_, history⟩ := ctx.history
  have valid := Agile.registered history (actor s).group (actor s).id k g found
  obtain ⟨reusable, candidate⟩ := candidate_eq image fresh fork sel ctx.sep run data ctx.hash ctx.chain
    ctx.genesis ctx.head checked issuer (ctx.pre _ _ dst) (fun nz => ctx.pre _ _ (ctx.proposed nz)) found valid
    ctx.stamps ctx.unique ctx.grantEnv (ctx.grant k g found) ctx.newEnv (ctx.possession k g found)
  have rep := edit_rep image fresh fork sel run ctx found
  have mgr : Agile.manager e.votes (updated s d m g) (survivor s) = true :=
    survivor_manager (C := nextCodec s c m k g (replacement s d)) image fresh fork sel ctx.sep run ctx.hash
      ⟨ctx.genesis.key, ctx.genesis.stamp, ctx.genesis.plan, ctx.genesis.nonzero⟩ rep
      (fun _ _ h => ctx.covers h) ctx.hint ctx.history (fun i => ctx.environment i)
  refine ⟨k, g, found, reusable, key_bytes image fresh fork sel ctx.sep.apart ctx.unique run, ?_, rep, mgr⟩
  have now := (edit_grant image fresh fork sel run).2.1
  apply deadline_step _ (by simp [action, Deadline.Action.deadlines, now])
  rw [Agile.step, candidate]
  simp [Option.filter, manager_signing, mgr]

/-- A successful edit at PC 0 of the pinned runtime is the deadline model's edit at the block's
time. For the state `o` at which the submitted profile was checked, and every model state, codec
and oracle that represent the entry state (`Context`): the issuer is a reusable registered key, the
new value's encoding is the six submitted words, the step succeeds with the updated state, the
post-state represents it under the next codec, and the survivor is a manager. -/
theorem edit_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) :
    ∃ o, Alike o b ∧ ∀ c m e reads, Context s b d o c m e reads →
      ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
        keyBytes (replacement s d) = editKeyBytes s ∧
        Deadline.step e (domain s) s.benvStat.time.toNat m (action s d m g) (survivor s) =
          some (updated s d m g) ∧
        Rep (nextCodec s c m k g (replacement s d)) reads (words s d) (updated s d m g) ∧
        Agile.manager e.votes (updated s d m g) (survivor s) = true := by
  obtain ⟨o, checked⟩ := edit_checked image fresh fork sel run
  exact ⟨o, checked.alike, fun _ _ _ _ ctx => edit_step image fresh fork sel run data checked ctx⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rep
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_step
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_bridge
