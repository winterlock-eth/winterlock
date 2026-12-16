import FlatV.BuiltinCheck
import FlatV.RetireGate
import FlatV.PresenceVerifier

/-! `_verify(key, digest, index, proof)` (entry 122): the key's profile is
admitted and not retired, and its verifier accepted the proof. A built-in
profile is checked in place (`checkBuiltin`, entry 141: the pinned verifier's
code hash, then the per-code call); any other profile is loaded from the table
and passes `Profiles.check` (entry 139: `Profiles.present`, then the adapter
call). The record `VerifyAt` keeps what each branch established. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `builtinCode & 0xff` is zero exactly when the code is (codes are below 4). -/
theorem code_test {c : Nat} (hc : c < 4) :
    Nat.toB256 (2^256 - (255 &&& c) % 2^256) = 0 ↔ c = 0 := by
  rw [toB256_eq_zero_iff]
  match c, hc with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

/-- The profile ID, the first word of the key at `y`. -/
def keyId (m : Mem) (y : Nat) : Nat := (mword m y).toNat

/-- A built-in profile: `checkBuiltin` passed on the key's material (`y+32`)
and height (`y+128`) words, at a state equal to the caller's. -/
def BuiltinCall (s : Sevm) (a : Devm) (m : Mem) (y digest idx : Nat) (ptr len : B256) : Prop :=
  builtinCode (keyId m y) ≠ 0 ∧
  BuiltinAsked s a (builtinCode (keyId m y)) (mword m (y+32)) (Nat.toB256 digest) (Nat.toB256 idx)
    (mword m (y+128)) ptr len

/-- A configured profile: the table profile (`ProfileAt` at `ptr'` in memory `pm`)
passed `Profiles.present` (entry 194 ran from `u` to `a` and returned true), then
its adapter answered one true word to the canonical payload. -/
def TableCall (s : Sevm) (b a : Devm) (m : Mem) (y digest idx : Nat) (ptr len : B256) : Prop :=
  builtinCode (keyId m y) = 0 ∧ len.toNat ≤ 32768 ∧
  ∃ (u : Devm) (pm : Mem) (ptr' : B256) (g : Nat) (t : B256) (tail : List B256),
    u.state = b.state ∧ (∃ f, Room pm f abiSpace) ∧
    ProfileAt pm ptr'.toNat (profileWord (sto b s.currentTarget) (keyId m y)) ∧
    SFunc.Run prog s (St u (ptr' :: t :: tail) pm g) t_3464_c194 (.returned a) ∧ Good a ∧
    StaticAnswered s a (adapterAt a.memory ptr').1.toB256.toAdr
      (payload s a.memory ptr' (mword m (y+32)) (Nat.toB256 digest) (Nat.toB256 idx)
        (mword m (y+128)) ptr len) (toU8 (be 32 1))

/-- What a successful `_verify` on the key at `y` and the proof slice
`ptr`/`len` establishes. `after` is the state at which the verifier was asked
(built-in) or the state after `Profiles.present` (configured); it equals the
caller's state. -/
structure VerifyAt (s : Sevm) (b : Devm) (m : Mem) (y digest idx : Nat) (ptr len : B256) : Type where
  after : Devm
  state : after.state = b.state
  gate : Gate s b (keyId m y)
  call : BuiltinCall s after m y digest idx ptr len ∨ TableCall s b after m y digest idx ptr len

def VerifiedAt (s : Sevm) (b : Devm) (m : Mem) (y digest idx : Nat) (ptr len : B256) : Prop :=
  Nonempty (VerifyAt s b m y digest idx ptr len)

/-- Retirement's call: the proof slice of the signed message. -/
abbrev VerifyCall (s : Sevm) (b : Devm) (m : Mem) (y digest idx : Nat) : Type :=
  VerifyAt s b m y digest idx (proofPtr s) (proofLen s)

def Verified (s : Sevm) (b : Devm) (m : Mem) (y digest idx : Nat) : Prop :=
  Nonempty (VerifyCall s b m y digest idx)

/-- Bytes `_verify` may allocate: the configured branch's profile copy and ABI call. -/
def verifySpace : Nat := 192 + abiSpace

/-- `_verify` (entry 122) for any proof slice `ptr`/`len`. The key at `y`
lies in allocated memory above the scratch words (a `RowAt` key pointer). -/
theorem verifyAtRun {y digest idx f n : Nat} {len ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f) (room : Room M f (verifySpace + n))
    (run : SFunc.Run prog s (St b (len :: ptr :: Nat.toB256 idx :: Nat.toB256 digest ::
      Nat.toB256 y :: tag :: S) M G) t_172d_c122 (.returned d)) :
    VerifiedAt s b M y digest idx ptr len ∧ ∃ a m g fe, a.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) ∧
      d = St a S m g ∧ Room m fe n ∧ f ≤ fe ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  have wf := room.wf
  have hi := room.high
  have hi' := hi; unfold verifySpace abiSpace at hi'
  have p := run.cut
  ow at p
  onorm at p
  have hid : (M.read y 32).1.toB256 = Nat.toB256 (mword M y).toNat := (toB256_toNat _).symm
  rw [hid] at p
  have wf1 : Mem.Wf (M.read y 32).2 := by mem_disch
  obtain ⟨_,_,e,p⟩ := enter (k := 164) (by decide) rfl p
  obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := admittedRun fork (B256.toNat_lt _) wf1 e
  clear e
  ow at p
  obrto p with h1
  · ow at p
    onorm at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch, sto_state sa1] at p
    simp only [mask8] at p
    onorm at h1
    have sc2 := sc1.trans (scratch_hash sc1.wf (Nat.toB256 (mword M y).toNat) (Nat.toB256 5))
    have sa2 : (afterSload s a1 (Nat.toB256 (mapSlot (mword M y).toNat 5))).state = b.state :=
      (loadState _ _ _).trans sa1
    have ret := sto_lt b s.currentTarget (mapSlot (mword M y).toNat 5)
    rcases ric_branch p with ⟨h2,_,p⟩ | ⟨h2,_,p⟩
    · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 138) (by decide) rfl p
    obtain ⟨g2,rfl⟩ := builtinRun e
    clear e
    ow at p
    have hm : (mword M y).toNat % 2^256 = (mword M y).toNat := Nat.mod_eq_of_lt (B256.toNat_lt _)
    have hc := builtinCode_lt (mword M y).toNat
    simp only [hm, List.set] at p
    onorm at p
    have unret : sto b s.currentTarget (mapSlot (mword M y).toNat 5) / 2^64 % 256 = 0 := by
      split at h2
      · rename_i hz
        simp only [Nat.reducePow] at hz ret ⊢
        omega
      · exact (h2 rfl).elim
    have gate : Gate s b (mword M y).toNat := ⟨h1,unret⟩
    clear h2
    have ct := code_test hc
    simp only [Nat.reducePow] at ct
    have room1 : Room (M.read y 32).2 f (192 + (abiSpace + n)) :=
      ⟨wf1,room.free,room.low,by unfold verifySpace at hi; omega⟩
    have room2 := sc2.room room1
    rcases ric_branch p with ⟨h3,_,p⟩ | ⟨h3,_,p⟩
    · rw [ct] at h3
      obtain ⟨loaded,stack,stor,codes,g,left,le,keep⟩ := verifier_load room2 fork p
      obtain ⟨at_,u,su,bound,⟨fr,rr⟩,g4,t4,tail4,after,run4,good4,sa4,ans4⟩ := loaded
      have e32 : (Nat.toB256 y + Nat.toB256 32).toNat = y + 32 := by
        rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
      have e128 : (Nat.toB256 y + Nat.toB256 128).toNat = y + 128 := by
        rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
      have hmat : (materialAt (((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2 (Nat.toB256 y)).1.toB256 = mword M (y+32) := by
        unfold materialAt
        rw [e32]
        change mword _ (y+32) = mword M (y+32)
        rw [sc2.same (y+32) (by omega)]
        unfold mword
        rw [read_snd, read_extend]
      have hheight : (heightAt (((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2 (Nat.toB256 y)).1.toB256 = mword M (y+128) := by
        unfold heightAt materialAt
        rw [read_snd, read_extend, e128]
        change mword _ (y+128) = mword M (y+128)
        rw [sc2.same (y+128) (by omega)]
        unfold mword
        rw [read_snd, read_extend]
      have slot := probeId_slot (heightAt (((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2 (Nat.toB256 y)).2 (Nat.toB256 (mword M y).toNat) 4
      rw [toNat_toB256', hm] at slot
      rw [slot] at at_ rr run4
      rw [sto_state sa2] at at_
      have prof : tableAt (sto b s.currentTarget) (mapSlot (mword M y).toNat 4) =
          profileWord (sto b s.currentTarget) (keyId M y) := by
        unfold profileWord keyId
        simp only [h3, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [prof] at at_
      rw [hmat, hheight] at ans4
      have tc : TableCall s b after M y digest idx ptr len :=
        ⟨h3,bound,u,_,_,g4,t4,tail4,su.trans sa2,⟨fr,rr⟩,at_,run4,good4,ans4⟩
      have k0 : Keeps M (M.read y 32).2 f := fun i _ _ => by
        unfold mword
        rw [read_snd, read_extend]
      refine ⟨⟨⟨after,sa4.trans (su.trans sa2),gate,Or.inr tc⟩⟩,d,d.memory,d.gasLeft,g,
        stor.trans (getStor_of_state sa2),fun x hx => ?_,St.self stack rfl,left,le,
        k0.thenKeep (sc2.keeps.thenKeep keep le_rfl) le_rfl⟩
      rw [← getCode_of_state sa2 x] at hx ⊢
      exact codes x hx
    · rw [Ne, ct] at h3
      ow at p
      onorm at p
      obtain ⟨d1,Y,_,hs1,lenY,⟨gas1,pr1⟩,st1,p⟩ := capture (k := 141) fork (by decide) rfl rfl
        (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial
          (.cons trivial (.cons trivial (.cons rfl .nil)))))))) p
      change Y.length = 1 at lenY
      obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp lenY
      ow at p
      obr p with good
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      have hc8 : builtinCode (mword M y).toNat < 256 := by omega
      have wf2 := room2.wf
      obtain ⟨asked,stor,codes,g,left,le,keep⟩ := builtinCheck (f := f) (n := n) fork hc8 (by
        refine ⟨by mem_disch,?_,room2.low,by unfold verifySpace abiSpace at hi; unfold askSpace; omega⟩
        simp only [read_snd, read_extend]
        exact room2.free) pr1 ⟨flag,_,st1,good⟩
      have hmat2 : ((((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2.read (32 + y) 32).1.toB256 = mword M (y+32) := by
        change mword _ (32+y) = mword M (y+32)
        rw [show 32 + y = y + 32 from Nat.add_comm _ _, sc2.same (y+32) (by omega)]
        unfold mword
        rw [read_snd, read_extend]
      have hheight2 : (((((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2.read (32 + y) 32).2.read (128 + y) 32).1.toB256 =
          mword M (y+128) := by
        rw [read_snd, read_extend]
        change mword _ (128+y) = mword M (y+128)
        rw [show 128 + y = y + 128 from Nat.add_comm _ _, sc2.same (y+128) (by omega)]
        unfold mword
        rw [read_snd, read_extend]
      rw [hmat2, hheight2] at asked
      have k0 : Keeps M (M.read y 32).2 f := fun i _ _ => by
        unfold mword
        rw [read_snd, read_extend]
      have k1 : Keeps (((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2 (((((m1.write 0 (Nat.toB256 (mword M y).toNat).toBytes).write 32
          (Nat.toB256 5).toBytes).read 0 64).2.read (32 + y) 32).2.read (128 + y) 32).2 f := fun i _ _ => by
        unfold mword
        rw [read_snd, read_extend, read_snd, read_extend]
      refine ⟨⟨⟨_,sa2,gate,Or.inl ⟨h3,asked⟩⟩⟩,d1,d1.memory,gas,g,stor.trans (getStor_of_state sa2),
        fun x hx => ?_,rfl,left,le,k0.thenKeep (sc2.keeps.thenKeep (k1.thenKeep keep le_rfl) le_rfl) le_rfl⟩
      rw [← getCode_of_state sa2 x] at hx ⊢
      exact codes x hx
  · onorm at h1 p
    ow at p
    rcases ric_branch p with ⟨h2,_,p⟩ | ⟨h2,_,p⟩
    · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    · simp only [h1, not_false_eq_true, ↓reduceIte] at h2
      exact absurd (eqCheck_ne_zero h2) (by decide)

/-- The verifier's own presence test, as `_present` reads it: the built-in
branch's code hash test (`checkBuiltin`) or the configured branch's
`Profiles.present` (entry 194, accepted). -/
theorem VerifyAt.observed {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (x : VerifyAt s b m y digest idx ptr len) :
    ObservedMatches x.after (keyId m y) (profileWord (sto b s.currentTarget) (keyId m y)) := by
  rcases x.call with ⟨hb,asked⟩ | ⟨hb,_,u,pm,q,g,t,tail,_,⟨f,room⟩,at_,run,good,_⟩
  · exact builtin_observed hb asked.hash _
  · rw [← toB256_toNat q] at run
    obtain ⟨v,vs,st,ne⟩ := good
    obtain ⟨ma,dr⟩ := check_presence_after fork room.wf at_ run (by
      rw [st]
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact ne)
    exact table_observed hb ma dr

/-- The same at the caller's state. -/
theorem VerifyAt.observed_at {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (x : VerifyAt s b m y digest idx ptr len) :
    ObservedMatches b (keyId m y) (profileWord (sto b s.currentTarget) (keyId m y)) :=
  (x.observed fork).transport x.state

/-- A configured profile's adapter, as called, runs its own code. -/
theorem VerifyAt.table_direct {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (x : VerifyAt s b m y digest idx ptr len)
    (hb : builtinCode (keyId m y) = 0) :
    getDelegatedCodeAddress (x.after.getCode
      (Nat.toB256 (profileWord (sto b s.currentTarget) (keyId m y)).adapter).toAdr) = none :=
  observed_direct hb (x.observed fork)

/-- EIP-7702 delegation code whose Keccak hash is `hash`. For `hash` a pinned
verifier's runtime hash (the hash of the deployed image, whose first byte is
not 0xef) such code and the image are a Keccak collision. -/
def DesignatorHash (code : ByteArray) (hash : B256) : Prop :=
  (getDelegatedCodeAddress code).isSome = true ∧ ByteArray.keccak 0 code.size code = hash

theorem pinned_ne_zero (c : Nat) : Nat.toB256 (builtinProfile c).dependencyRuntime ≠ 0 := by
  rw [Ne, toB256_eq_zero_iff]
  unfold builtinProfile
  repeat' split
  all_goals decide

theorem hash_of_extHash {a : Devm} {x : Adr} {h : B256} (eq : extHash a x = h) (nz : h ≠ 0) :
    ByteArray.keccak 0 (a.getCode x).size (a.getCode x) = h := by
  unfold extHash at eq
  split at eq
  · exact (nz eq.symm).elim
  · exact eq

/-- A built-in profile's pinned verifier, as called, runs its own code, or its
code is a delegation whose hash is the pinned runtime hash (`DesignatorHash`:
a Keccak collision with the pinned image). -/
theorem VerifyAt.builtin_direct {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (x : VerifyAt s b m y digest idx ptr len) (hb : builtinCode (keyId m y) ≠ 0) :
    getDelegatedCodeAddress (x.after.getCode
        (Nat.toB256 (builtinProfile (builtinCode (keyId m y))).dependency).toAdr) = none ∨
      DesignatorHash (x.after.getCode
        (Nat.toB256 (builtinProfile (builtinCode (keyId m y))).dependency).toAdr)
        (Nat.toB256 (builtinProfile (builtinCode (keyId m y))).dependencyRuntime) := by
  rcases x.call with ⟨_,asked⟩ | ⟨h0,_⟩
  · have code := hash_of_extHash asked.hash (pinned_ne_zero _)
    cases e : getDelegatedCodeAddress (x.after.getCode
        (Nat.toB256 (builtinProfile (builtinCode (keyId m y))).dependency).toAdr) with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr ⟨by rw [e]; rfl,code⟩
  · exact (hb h0).elim

/-- Retirement's form: the proof slice of the signed message. -/
theorem verifyRun {y digest idx f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f) (room : Room M f (verifySpace + n))
    (run : SFunc.Run prog s (St b (proofLen s :: proofPtr s :: Nat.toB256 idx :: Nat.toB256 digest ::
      Nat.toB256 y :: tag :: S) M G) t_172d_c122 (.returned d)) :
    Verified s b M y digest idx ∧ ∃ a m g fe, a.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) ∧
      d = St a S m g ∧ Room m fe n ∧ f ≤ fe ∧ Keeps M m f :=
  verifyAtRun fork hy hyf room run

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.verifyAtRun
#print axioms Blanc.Lift.FlatSafeOwner.verifyRun
#print axioms Blanc.Lift.FlatSafeOwner.VerifyAt.observed
#print axioms Blanc.Lift.FlatSafeOwner.VerifyAt.builtin_direct
