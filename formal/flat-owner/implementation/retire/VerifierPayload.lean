import FlatV.AbiPayload
import FlatV.RetireVerify

/-! What `_verify` established, without memory: the verifier of the key's
profile accepted the proof bytes `sig` for the key word, digest, index and
height. A built-in profile's pinned verifier received the per-code input
(`BuiltinAccepts`); a configured profile's adapter received the canonical ABI
payload (`adapterInputAt`). Both are functions of `sig`, so a soundness premise
about the verifiers can quantify over the signature bytes. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {a b : Devm}

/-- A slice of a slice, inside it. -/
theorem sliceD_inner {L : List UInt8} {n b m : Nat} (h : b + m ≤ n) :
    ((List.takeD n L 0).drop b).takeD m 0 = (L.drop b).takeD m 0 := by
  induction b generalizing n L with
  | zero =>
    simp only [List.drop_zero, Nat.zero_add] at h ⊢
    induction m generalizing n L with
    | zero => rfl
    | succ m ih =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      cases L <;> simp only [List.takeD_succ, List.head?_nil, List.head?_cons, Option.getD_none,
        Option.getD_some, List.tail_nil, List.tail_cons] <;> rw [ih (n := n) (by omega)]
  | succ b ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    cases L with
    | nil =>
      simp only [List.takeD_succ, List.head?_nil, Option.getD_none, List.tail_nil, List.drop_succ_cons,
        List.drop_nil]
      rw [ih (n := n) (L := []) (by omega), List.drop_nil]
    | cons x L =>
      simp only [List.takeD_succ, List.head?_cons, Option.getD_some, List.tail_cons, List.drop_succ_cons]
      exact ih (by omega)

theorem sliceD_sliceD' (xs : Bytes) {a n b m : Nat} (h : b + m ≤ n) :
    (xs.sliceD a n 0).sliceD b m 0 = xs.sliceD (a + b) m 0 := by
  unfold List.sliceD
  rw [sliceD_inner h, List.drop_drop]

/-- The 32-byte word at offset `i` of the proof bytes. -/
def sigWord (sig : Bytes) (i : Nat) : B256 := Bytes.toB256 (sig.sliceD i 32 0)

/-- leanSPHINCS-f's packed input: key, digest, proof. -/
def lsfBytes (key digest : B256) (sig : Bytes) : Bytes := key.toBytes ++ (digest.toBytes ++ sig)

/-- `originalInput` with the proof bytes as an argument. -/
def originalBytes (key digest : B256) (sig : Bytes) : Bytes :=
  toU8 (be 4 0x2bf6eda8) ++ ((key <<< 128).toBytes ++
    ((~~~Nat.toB256 340282366920938463463374607431768211455 &&& key).toBytes ++
    (digest.toBytes ++ ((Nat.toB256 128).toBytes ++ ((Nat.toB256 5684).toBytes ++
    (sig ++ List.replicate 12 0))))))

/-- `d6Input` with the chain bytes as an argument. -/
def d6Bytes (seed idx digest : B256) (body : Bytes) (L : Nat) : Bytes :=
  toU8 (be 4 0x1a926dff) ++ ((Nat.toB256 1851130905624).toBytes ++
    ((seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes ++
    ((idx &&& Nat.toB256 18446744073709551615).toBytes ++ (digest.toBytes ++ ((Nat.toB256 160).toBytes ++
    ((Nat.toB256 L).toBytes ++ (body ++ List.replicate (pad L) (0 : UInt8))))))))

/-- WOTS D6 (code 3) on the proof bytes: root and seed are its first two words,
the chains follow. -/
structure D6Accepts (s : Sevm) (a : Devm) (dep key digest idx height : B256) (sig : Bytes) : Prop where
  depth : 0 < height.toNat % 256 ∧ height.toNat % 256 ≤ 64
  index : idx.toNat % 2^64 < 2^(height.toNat % 256)
  length : sig.length = 64 + (height.toNat % 256 * 24 + 1176)
  seed : (sigWord sig 32).toNat < 2^128
  root : sigWord sig 0 ≠ Nat.toB256 0
  aligned : (sigWord sig 0).toNat % 2^64 = 0
  key : Nat.toB256 (kec (toU8 (be 32 64775454037717617619708075250042146399143719883093989842096398604732096051073) ++
    ((sigWord sig 0).toBytes ++
    (sigWord sig 32 &&& Nat.toB256 340282366920938463463374607431768211455).toBytes))) = key
  asked : Asked s a dep (d6Bytes (sigWord sig 32) idx digest (sig.sliceD 64 (height.toNat % 256 * 24 + 1176) 0)
    (height.toNat % 256 * 24 + 1176)) (sigWord sig 0) (Nat.toB256 0)

/-- The pinned verifier of built-in code `c` accepted `sig`. -/
def BuiltinAccepts (s : Sevm) (a : Devm) (c : Nat) (key digest idx height : B256) (sig : Bytes) : Prop :=
  if c = 1 then idx.toNat % 2^64 = 0 ∧ height.toNat % 256 = 0 ∧ sig.length = 4660 ∧
    Asked s a (Nat.toB256 (builtinProfile c).dependency) (lsfBytes key digest sig) (Nat.toB256 1) (Nat.toB256 1)
  else if c = 2 then idx.toNat % 2^64 = 0 ∧ height.toNat % 256 = 0 ∧ sig.length = 5684 ∧
    Asked s a (Nat.toB256 (builtinProfile c).dependency) (originalBytes key digest sig) (Nat.toB256 1)
      (Nat.toB256 0)
  else D6Accepts s a (Nat.toB256 (builtinProfile c).dependency) key digest idx height sig

/-- The verifier of profile `p` (ID `id`) accepted `sig`: the pinned verifier
of a built-in, or the adapter of a configured profile, which answered exactly
one true word to the canonical payload. -/
def Accepts (s : Sevm) (a : Devm) (id : Nat) (p : Profile) (key digest idx height : B256) (sig : Bytes) : Prop :=
  (builtinCode id ≠ 0 ∧ BuiltinAccepts s a (builtinCode id) key digest idx height sig) ∨
  (builtinCode id = 0 ∧ sig.length ≤ 32768 ∧ StaticAnswered s a (Nat.toB256 p.adapter).toAdr
    (adapterInputAt p key.toNat digest.toNat idx.toNat height.toNat sig) (toU8 (be 32 1)))

/-- Acceptance depends on the account state only. -/
theorem Accepts.state {id : Nat} {p : Profile} {key digest idx height : B256} {sig : Bytes}
    (h : a.state = b.state) (yes : Accepts s a id p key digest idx height sig) :
    Accepts s b id p key digest idx height sig := by
  rcases yes with ⟨hb,acc⟩ | ⟨hb,cap,ans⟩
  · refine Or.inl ⟨hb,?_⟩
    unfold BuiltinAccepts at acc ⊢
    split
    · rename_i h1
      rw [ite_eq_left h1] at acc
      exact ⟨acc.1,acc.2.1,acc.2.2.1,acc.2.2.2.state h⟩
    · rename_i h1
      rw [ite_eq_right h1] at acc
      split
      · rename_i h2
        rw [ite_eq_left h2] at acc
        exact ⟨acc.1,acc.2.1,acc.2.2.1,acc.2.2.2.state h⟩
      · rename_i h2
        rw [ite_eq_right h2] at acc
        exact {acc with asked := acc.asked.state h}
  · exact Or.inr ⟨hb,cap,answered_state h ans⟩

theorem word_of_slice {ptr len : B256} {i : Nat} (fit : i + 32 ≤ len.toNat)
    (span : ptr.toNat + len.toNat < 2^256) :
    sigWord (s.data.sliceD ptr.toNat len.toNat 0) i = Sevm.dataWord s (Nat.toB256 i + ptr) := by
  unfold sigWord Sevm.dataWord
  rw [sliceD_sliceD' _ fit]
  congr 2
  conv_rhs => rw [← toB256_toNat ptr]
  rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega), Nat.add_comm]

theorem body_of_slice {ptr len : B256} {i l : Nat} (fit : i + l ≤ len.toNat)
    (span : ptr.toNat + len.toNat < 2^256) :
    (s.data.sliceD ptr.toNat len.toNat 0).sliceD i l 0 = s.data.sliceD (Nat.toB256 i + ptr).toNat l 0 := by
  rw [sliceD_sliceD' _ fit]
  congr 1
  conv_rhs => rw [← toB256_toNat ptr]
  rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- `checkBuiltin`'s per-code facts on the calldata slice, as acceptance of its bytes. -/
theorem BuiltinAsked.accepts {c : Nat} {key digest idx height ptr len : B256}
    (asked : BuiltinAsked s a c key digest idx height ptr len) (span : ptr.toNat + len.toNat < 2^256) :
    BuiltinAccepts s a c key digest idx height (s.data.sliceD ptr.toNat len.toNat 0) := by
  unfold BuiltinAccepts
  have hl : (s.data.sliceD ptr.toNat len.toNat 0).length = len.toNat := sliceD_length _ _ _ _
  split
  · rename_i h1
    obtain ⟨i,hh,l,yes⟩ := asked.lsf h1
    have l' : len.toNat = 4660 := by rw [l]; rfl
    rw [hl, l']
    exact ⟨i,hh,rfl,yes⟩
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨i,hh,l,yes⟩ := asked.original h2
      have l' : len.toNat = 5684 := by rw [l]; rfl
      rw [hl, l']
      exact ⟨i,hh,rfl,yes⟩
    · rename_i h2
      obtain ⟨depth,index,l,seed,root,aligned,key,yes⟩ := asked.d6 h1 h2
      have hd : height.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      have l' : len.toNat = 64 + (height.toNat % 256 * 24 + 1176) := by
        rw [l, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
      have w0 := word_of_slice (s := s) (i := 0) (by omega) span
      have w32 := word_of_slice (s := s) (i := 32) (by omega) span
      have body := body_of_slice (s := s) (i := 64) (l := height.toNat % 256 * 24 + 1176) (by omega) span
      refine ⟨depth,index,by rw [hl, l'],?_,?_,?_,?_,?_⟩
      · rw [w32]; exact seed
      · rw [w0]; exact root
      · rw [w0]; exact aligned
      · rw [w0, w32]; exact key
      · rw [w0, w32, body]
        exact yes

/-- What `_verify` established, without memory. The bounds hold for
management (index zero, a row's height below 256) and for votes. -/
theorem VerifyAt.accepts {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (x : VerifyAt s b m y digest idx ptr len)
    (index : idx < 2^64) (depth : (mword m (y+128)).toNat < 2^8)
    (span : ptr.toNat + len.toNat < 2^256) :
    Accepts s x.after (keyId m y) (profileWord (sto b s.currentTarget) (keyId m y))
      (mword m (y+32)) (Nat.toB256 digest) (Nat.toB256 idx) (mword m (y+128))
      (s.data.sliceD ptr.toNat len.toNat 0) := by
  rcases x.call with ⟨hb,asked⟩ | ⟨hb,cap,u,pm,q,g,t,tail,_,⟨f,room⟩,at_,run,_,ans⟩
  · exact Or.inl ⟨hb,asked.accepts span⟩
  · have sc := presentScratch fork u x.after q (t :: tail) pm g room.wf run
    have at' := at_.scratch sc
    have room' := sc.room room
    have wf := room'.wf
    have hq := at'.hi
    have off (j : Nat) (hj : j ≤ 192) : (q + Nat.toB256 j).toNat = q.toNat + j := by
      conv_lhs => rw [← toB256_toNat q]
      rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    have adapter : (adapterAt x.after.memory q).1.toB256 = Nat.toB256
        (profileWord (sto b s.currentTarget) (keyId m y)).adapter := at'.adapter
    have dep : (depAt x.after.memory q).1.toB256 = Nat.toB256
        (profileWord (sto b s.currentTarget) (keyId m y)).dependency := by
      unfold depAt adapterAt
      rw [read_snd, read_extend, off 64 (by decide)]
      exact at'.dependency
    have params : (paramsAt x.after.memory q).1.toB256 = Nat.toB256
        (profileWord (sto b s.currentTarget) (keyId m y)).parameters := by
      unfold paramsAt depAt adapterAt
      rw [read_snd, read_extend, read_snd, read_extend, off 128 (by decide)]
      exact at'.parameters
    rw [adapter, ← toB256_toNat (mword m (y+32)), ← toB256_toNat (mword m (y+128)),
      payload_bytes room' cap dep params at'.dependencyBound index depth] at ans
    refine Or.inr ⟨hb,by rw [sliceD_length]; exact cap,?_⟩
    rw [toNat_toB256' idx, Nat.mod_eq_of_lt (by omega)]
    exact ans

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.Accepts.state
#print axioms Blanc.Lift.FlatSafeOwner.VerifyAt.accepts
