import FlatV.DigestProof
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- The remaining ABI obligations exclude the digest, which is now derived. -/
structure AdapterEncoding (c : Codec) (x : Invocation s b) (k : Credential) : Prop where
  adapter : x.target = (Nat.toB256 (keyProfile s b c k).adapter).toAdr
  bytes : x.input = adapterInput (keyProfile s b c k) (keyMaterial k.key) x.digest.toNat (proofBytes s)

/-- Authority refinement for this execution. The witnesses come from the
bytecode. Interpretation laws concern only their specific observations. -/
theorem retire_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) :
    Retired s b d ∧ ∃ (i : Inspection s b (actor s)) (j : Inspection s d (witness s)) (x : Invocation s b),
    ∃ (source : RowInput s i.state (rowId (actor s)) i.ptr)
      (survivor : RowInput s j.state (rowId (witness s)) j.ptr)
      (key : RowInput s x.row (cdw s 4) x.ptr),
    Allocated source.mem 0 → Allocated survivor.mem 0 → Allocated key.mem digestSpace →
    ∀ (c : Codec) (m : Agile.State) (e : Agile.Env) (reads : Agile.Row → Scheme → Prop),
    c.slot = mapSlot → TargetEpoch c s b m → Rep c reads (words s b) m →
    (∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)) →
    (∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key)) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)) →
    (∀ k g, Agile.row m (witness s) = some (k,g) → reads (witness s) (scheme k.key)) →
    ProfileLaw c e i → ProfileLaw c e j → Canonical m (actor s) → Canonical m (witness s) →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      ∀ r v, reads r v → Lookup s b c m g r v) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → AdapterEncoding c x k ∧ AdapterSound c m e x k g) →
    ∃ k g t, Authorized s m e k g ((proofBytes s).map UInt8.toNat) ∧
      Agile.step e (domain s) m (.edit m.ledger.current.base.era
        ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager e t (witness s) = true := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := b) (r := actor s) (by rw [rowId_actor]; exact checks.issuer)
  obtain ⟨j⟩ := inspect (s := s) (b := d) (r := witness s) (by rw [rowId_witness]; exact checks.survivor)
  obtain ⟨x⟩ := invocation checks
  obtain ⟨source⟩ := row_input i.read
  obtain ⟨survivor⟩ := row_input j.read
  obtain ⟨key⟩ := row_input x.read
  refine ⟨call,i,j,x,source,survivor,key,?_⟩
  intro freeI freeJ freeK c m e reads hash target pre src dst coverSrc coverDst profI profJ keysI keysJ layout adapter
  have lawI := read_law fork hash (by rw [rowId_actor]; exact call.signer)
    (by rw [rowId_actor]; rfl) source freeI profI
  have lawJ := read_law fork hash (by rw [rowId_witness]; exact call.survivor)
    (by rw [rowId_witness]; rfl) survivor freeJ profJ
  obtain ⟨k,g,row,mgr,sep,surv⟩ := manager_pair call pre src dst lawI lawJ keysI keysJ
    (fun k g h => layout k g h (witness s))
  obtain ⟨wire,sound⟩ := adapter k g row
  have digest := digest_law fork call hash x key freeK (pre _ _ (coverSrc k g row)) target row
  have codec : Encoding c m x k g := ⟨digest,wire.adapter,wire.bytes⟩
  have auth : Authorized s m e k g ((proofBytes s).map UInt8.toNat) :=
    ⟨row,mgr,verifier_of_answer codec sound,sep,surv⟩
  obtain ⟨t,step,rep,kept,_⟩ := call.step auth pre (coverSrc k g row) coverDst (layout k g row)
  exact ⟨k,g,t,auth,step,rep,kept⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_bridge
#eval Blanc.Lift.FlatSafeOwner.retireSelector
