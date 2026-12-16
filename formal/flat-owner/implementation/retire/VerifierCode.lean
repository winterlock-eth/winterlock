import FlatV.RetireReceipt

/-! The verifier call of a successful retirement at the call level, restated on
the `Invocation` record: the issuer's profile passed the presence check
(`verifier_code`), and the call ran the code stored at the called address
(`verifier_direct`). A configured profile's adapter is not a delegation (the
presence check tests it), so no delegation premise is needed. A built-in
profile's verifier is not a delegation, or it is one whose bytes hash to the
pinned runtime hash (a Keccak collision with the pinned image). -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}

/-- The issuer's profile passed the presence check `_verify` ran, stated about the
pre-state: for a built-in profile the pinned verifier's code hash, for a configured
one the pinned adapter and dependency code, neither a delegation. -/
theorem verifier_code (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    ObservedMatches b (Agile.ident (scheme k.key)) (keyProfile s b c k) := by
  obtain ⟨v⟩ := x.verified
  obtain ⟨hid,_,_⟩ := invocation_key call hash genesis x rep row kind
  have h := (v.observed fork).transport (v.state.trans x.same)
  rw [hid,invocation_profile hash x] at h
  exact h

theorem adapterInputAt_words (p : Profile) (key digest : Nat) (sig : Bytes) :
    adapterInputAt p (Nat.toB256 key).toNat (Nat.toB256 digest).toNat (Nat.toB256 0).toNat
      (Nat.toB256 0).toNat sig = adapterInput p key digest sig := by
  have w : (2:Nat)^256 = 256^32 := by norm_num
  unfold adapterInputAt adapterInput
  simp only [toNat_toB256',Nat.zero_mod]
  rw [w,be_mod,be_mod]

/-- A configured profile: the child message went to the adapter and ran the
adapter's own code on the canonical input and returned the word one. A built-in
profile: the pinned verifier's code is not a delegation, or a delegation whose
bytes hash to the pinned runtime hash. The theorem does not claim that the adapter
consults its dependency or implements the intended signature scheme. -/
theorem verifier_direct (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false)
    (span : (proofPtr s).toNat + (proofLen s).toNat < 2^256) :
    let id := Agile.ident (scheme k.key)
    let p := keyProfile s b c k
    ObservedMatches b id p ∧
    (builtinCode id = 0 →
      let a := (Nat.toB256 p.adapter).toAdr
      let input := adapterInput p (keyMaterial k.key) (modelHash s c m g (deadlineOf s)) (proofBytes s)
      ∃ (parent child : Devm) (xl : Xlot) (gas : Nat), parent.state = b.state ∧
        Xlot.Filled xl ∧ ProcessMessage
          (callMsg s parent gas 0 s.currentTarget a a true true input (b.getCode a) false)
          xl (.ok child) ∧ child.error.isSome = false ∧ child.output = toU8 (be 32 1)) ∧
    (builtinCode id ≠ 0 →
      let dep := (Nat.toB256 (builtinProfile (builtinCode id)).dependency).toAdr
      getDelegatedCodeAddress (b.getCode dep) = none ∨
        DesignatorHash (b.getCode dep) (Nat.toB256 (builtinProfile (builtinCode id)).dependencyRuntime)) := by
  intro id p
  have obs := verifier_code fork call hash genesis x rep row kind
  refine ⟨obs,?_,?_⟩
  · intro zero a input
    have acc := verifier_payload fork call hash genesis x rep target row kind span
    rcases acc with ⟨nz,_⟩ | ⟨_,_,answer⟩
    · exact absurd zero nz
    rw [adapterInputAt_words] at answer
    obtain ⟨parent,child,xl,dp,na,code,gas,state,choice,filled,msg,ok,out⟩ := answer
    rcases choice with ⟨_,rfl,rfl,rfl⟩ | ⟨_,delegated,_⟩
    · exact ⟨parent,child,xl,gas,state,filled,msg,ok,out⟩
    · rcases obs with ⟨nz,_⟩ | ⟨_,_,direct⟩
      · exact absurd zero nz
      · rw [direct.1] at delegated
        cases delegated
  · intro nz dep
    obtain ⟨v⟩ := x.verified
    obtain ⟨hid,_,_⟩ := invocation_key call hash genesis x rep row kind
    have h := v.builtin_direct (by rw [hid]; exact nz)
    rw [hid,getCode_of_state (v.state.trans x.same)] at h
    exact h

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.verifier_code
#print axioms Blanc.Lift.FlatSafeOwner.verifier_direct
