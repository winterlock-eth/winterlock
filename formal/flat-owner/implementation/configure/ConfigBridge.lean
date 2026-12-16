import FlatV.ConfigStep

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- The interpretation obligations of one configure call, for a model state `m`,
codec `c`, oracle `e` and lookup set `reads` (as for retirement): the layout and
genesis laws, the representation of the pre-state, separation of the written
words from every word a lookup reads, coverage of the issuer, the survivor and the
target, the profile environments of the two manager inspections and of the
submitted profile, reachability, and the issuer's verifier interpretation. -/
structure Context (s : Sevm) (b d : Devm) (i : Inspection s b (actor s)) (j : Inspection s d (survivor s))
    (u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  pre : Rep c reads (words s b) m
  sep : cdw s 228 ≠ 0 → Separated (targetId s)
  named : BuiltinNamed s
  frames : ∀ r v, reads r v → Frame s b c r v
  source : ∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)
  hint : ∀ k n, live c (words s d) (survivor s) = some (k,n) → reads (survivor s) (scheme k.key)
  cover : reads (actor s) (target s)
  envI : ProfileEnvironment c e.votes i
  envJ : ProfileEnvironment c e.votes j
  env : TargetEnvironment s u e.votes
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    VerifierSound s b c m e k g

/-- The deadline model's configure step at the block's time, from the execution's
storage facts and the interpretation laws, as before the port: the two inspections
read the issuer as a manager of the represented pre-state and the survivor as one of
the represented post-state (no manager fact is assumed), the order is permitted, the
post-state represents `next`, and the survivor is a manager after the step. -/
theorem step {i : Inspection s b (actor s)} {j : Inspection s d (survivor s)} {u : Devm}
    (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (effect : Effect s b d)
    (data : s.data.length < 2^256)
    (code : ∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x)
    (observed : cdw s 228 ≠ 0 → PresentFor u (targetId s) (proposed s))
    (ctx : Context s b d i j u c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m g = configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m g) (survivor s) = some (next s m g) ∧
      Rep c reads (words s d) (next s m g) ∧
      Agile.manager e.votes (next s m g) (survivor s) = true := by
  obtain ⟨_,run⟩ := ctx.history
  have keys := canonical_reachable run
  have lawI := read_law fork ctx.hash (by rw [rowId_actor]; exact auth.signer)
    (by rw [rowId_actor]; rfl) ctx.genesis (profile_law fork ctx.hash ctx.envI)
  have lawJ := read_law fork ctx.hash (by rw [rowId_survivor]; exact auth.survivor)
    (by rw [rowId_survivor]; rfl) (ctx.genesis.keep code) (profile_law fork ctx.hash ctx.envJ)
  obtain ⟨k,stamp,issuer⟩ := manager_facts i lawI
  have rep := ctx.pre _ _ (ctx.source _ _ issuer.found)
  obtain ⟨g,row,_⟩ := live_registration rep issuer.found
  have enabled := rep.catalog.symm.trans issuer.enabled
  have mgr := manager_of_row (keys _) row issuer.right enabled (issuer.present (rep.kindOf enabled))
  have post : Rep c reads (words s d) (next s m g) :=
    preserve_rep ctx.hash auth effect ctx.sep ctx.named ctx.frames ctx.pre
  obtain ⟨w,_,fact⟩ := manager_facts j lawJ
  have covered := post _ _ (ctx.hint _ _ fact.found)
  obtain ⟨_,liveRow,_⟩ := live_registration covered fact.found
  have on := covered.catalog.symm.trans fact.enabled
  have canon : Canonical (next s m g) (survivor s) := keys (survivor s)
  have survived := manager_of_row canon liveRow fact.right on (fact.present (covered.kindOf on))
  obtain ⟨kind,digest,result⟩ := model_step fork auth effect ctx.hash ctx.genesis data rep
    (ctx.pre _ _ ctx.cover) row mgr observed ctx.env (ctx.sound k g row) survived
  exact ⟨k,g,row,kind,digest,result,post,survived⟩


/-- A successful configure at PC 0 of the pinned runtime is the deadline model's
configure step at the block's time, under the interpretation laws: the issuer and
the survivor are inspected as managers, the submitted profile's presence is
observed at `u` (a state with the pre-state's storage and nonempty code), and for
every model state, codec and oracle that represent the pre-state the step leads
to `next`, which the post-state represents, and leaves the survivor a manager.
Retiring also works for a previously fresh scheme and never needs its code. -/
theorem configure_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) :
    Authorized s b ∧ Effect s b d ∧
    ∃ (i : Inspection s b (actor s)) (j : Inspection s d (survivor s)) (u : Devm),
      u.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) ∧
    ∀ (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    Context s b d i j u c m e reads →
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m g = configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m g) (survivor s) = some (next s m g) ∧
      Rep c reads (words s d) (next s m g) ∧
      Agile.manager (e.signing (action s m g)) (next s m g) (survivor s) = true := by
  obtain ⟨auth,effect,code,sur,_⟩ := configure_logged image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := b) (r := actor s)
    (by rw [rowId_actor]; have := auth.signer; omega) (by rw [rowId_actor]; exact auth.manager)
  obtain ⟨j⟩ := inspect (s := s) (b := d) (r := survivor s)
    (by rw [rowId_survivor]; have := auth.survivor; omega) (by rw [rowId_survivor]; exact sur)
  have witness : ∃ u : Devm, u.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) ∧
      (cdw s 228 ≠ 0 → PresentFor u (targetId s) (proposed s)) := by
    by_cases off : cdw s 228 = 0
    · exact ⟨b,rfl,fun _ _ => rfl,fun on => absurd off on⟩
    · have w := effect
      rw [Effect,ite_eq_right off] at w
      obtain ⟨u,st,kept,present⟩ := w.present
      exact ⟨u,st,kept,fun _ => present⟩
  obtain ⟨u,st,kept,observed⟩ := witness
  refine ⟨auth,effect,i,j,u,st,kept,?_⟩
  intro c m e reads ctx
  obtain ⟨k,g,row,kind,digest,result,post,survived⟩ := step fork auth effect data code observed ctx
  exact ⟨k,g,row,kind,digest,result,post,by rw [manager_signing]; exact survived⟩

end Blanc.Lift.FlatSafeOwner.Config
