import FlatV.EditHistory

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {v : Scheme} {k : Credential} {g : Local.Group} {r : Agile.Row}

/-- Interpretation of a successfully observed profile, restricted to a
single scheme and the storage used for the observation. -/
structure Interprets (s : Sevm) (b : Devm) (e : Agile.Env) (v : Scheme) : Prop where
  registered : profileHash (evmProfile s b (Agile.ident v)) = Agile.ident v
  digest : let p := profileDescriptor (evmProfile s b (Agile.ident v))
           e.digest p = descriptorHash p
  observe : ∀ (u : Devm), u.getStor = b.getStor → ProfileMatches u (evmProfile s b (Agile.ident v)) →
    e.observe v = observeProfile u (evmProfile s b (Agile.ident v))

theorem active_of_check (hash : c.slot = mapSlot) (rep : RepAt c (words s b) m r v)
    (env : Interprets s b e v) (gate : Gate s b (Agile.ident v))
    (same : d.getStor = b.getStor) (matched : ProfileMatches d (evmProfile s b (Agile.ident v))) :
    Agile.active e m.catalog v = true := by
  have enabled : m.catalog v = .enabled := by
    rw [← rep.catalog]
    obtain ⟨admit,ret⟩ := gate
    simp only [phase, words, hash, retired, admitted, era, Field.read, Nat.div_one,
      Nat.reduceMul, Nat.reducePow] at admit ret ⊢
    simp [ret,admit]
  have kind := rep.kindOf enabled
  rw [profileOf_evm _ hash] at kind
  have lt : (evmProfile s b (Agile.ident v)).dependencyRuntime < 2^256 :=
    Nat.mod_lt _ (by decide : 0 < 2^256)
  rw [Agile.active,Agile.present,env.observe d same matched,observeProfile]
  simp only [enabled,decide_true,Bool.true_and,matched,↓reduceIte,Option.any_some,decide_eq_true_eq]
  exact ⟨kind,env.digest.trans ((descriptor_hash lt).trans env.registered)⟩

/-- Only responses to the canonical input, under the stored code checks,
need to be interpreted. The role and statement are fixed by the caller. -/
def SoundFor (s : Sevm) (b : Devm) (e : Agile.Env) (k : Credential)
    (digest : Nat) (statement : Agile.Statement) :=
  let p := evmProfile s b (Agile.ident (scheme k.key))
  ∀ (after : Devm) (sig : Bytes), after.getStor = b.getStor → ProfileMatches after p →
    sig.length ≤ 32768 →
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p (keyMaterial k.key) digest 0 (keyHeight k.key) sig) (toU8 (be 32 1)) →
    e.verify k.key statement (sig.map UInt8.toNat) = true

theorem accepted_model {role field digest : Nat} {statement : Agile.Statement}
    (hash : c.slot = mapSlot) (rep : RepAt c (words s b) m r (scheme k.key))
    (env : Interprets s b e (scheme k.key)) (sound : SoundFor s b e k digest statement)
    (eq : digest = editHash s (words s b) role) (a : Accepted s b (signing k) role field) :
    Agile.checkKey e m.catalog k.key statement (bytesAt s field) = true := by
  obtain ⟨gate,cap,after,same,matched,reply⟩ := a
  refine Bool.and_eq_true_iff.mpr ⟨active_of_check hash rep env gate same matched,?_⟩
  apply sound after _ same matched
  · rw [sliceD_length]
    exact cap
  rw [eq]
  exact reply

theorem installed_active (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (rep : RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (env : Interprets s b e (scheme (installed s d).key)) :
    Agile.active e m.catalog (scheme (installed s d).key) = true := by
  obtain ⟨checked,same,v,_,_,post⟩ := edit_path image fresh fork sel nz run
  have id : Agile.ident (scheme (installed s d).key) = keyWord s 68 0 :=
    congrArg SigningKey.id (installed_signing (post.stored apart))
  obtain ⟨⟨admit,ret⟩,obs⟩ := v.active
  have matched := observed_profile fork hash obs
  have eq : words s checked = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
  rw [eq,profileOf_evm _ hash] at matched
  simp only [sto_of_stor (congrFun same)] at admit ret
  apply active_of_check hash rep env _ same
  · rw [id]
    exact matched
  rw [id]
  exact ⟨admit,ret⟩

end Blanc.Lift.FlatSafeOwner.Edit
