import FlatV.RetireAnswer
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The compiler's `bytes calldata` encoder (entry 204): the length word at `pos`,
the CALLDATACOPY after it and one zero word at the unrounded end. -/
def bytesImage (s : Sevm) (m : Mem) (pos ptr len : B256) : Mem :=
  ((m.write pos.toNat len.toBytes).write (pos + Nat.toB256 32).toNat (s.data.sliceD ptr.toNat len.toNat 0)).write
    (pos + len + Nat.toB256 32).toNat (Nat.toB256 0).toBytes

/-- The end it returns: the length word, then the data rounded up to whole words. -/
def bytesEnd (pos len : B256) := pos + ((len + Nat.toB256 31) &&& Nat.toB256 (2^256-32)) + Nat.toB256 32

theorem bytesEncoded {ptr len pos : B256}
    (run : SFunc.Run prog s (St b (ptr :: len :: pos :: tag :: S) M G) t_4b15_c204 (.returned d)) :
    ∃ g, d = St b (bytesEnd pos len :: S) (bytesImage s M pos ptr len) g := by
  have p := run.cut
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

/-- ABI argument area, including the actual CALLDATACOPY and trailing zero. -/
def encodeArgs (s : Sevm) (m : Mem) (start dep params key digest idx height ptr len : B256) : Mem :=
  let m := m.write start.toNat (dep &&& Nat.toB256 (2^160-1)).toBytes
  let m := m.write (start + Nat.toB256 32).toNat params.toBytes
  let m := m.write (start + Nat.toB256 64).toNat key.toBytes
  let m := m.write (start + Nat.toB256 96).toNat digest.toBytes
  let m := m.write (start + Nat.toB256 128).toNat (idx &&& Nat.toB256 (2^64-1)).toBytes
  let m := m.write (start + Nat.toB256 160).toNat (height &&& Nat.toB256 255).toBytes
  let m := m.write (start + Nat.toB256 192).toNat (Nat.toB256 224).toBytes
  bytesImage s m (start + Nat.toB256 224) ptr len

def endOfArgs (start len : B256) := bytesEnd (start + Nat.toB256 224) len

/-- The old (single-function) encoder's form of the end pointer. -/
theorem endOfArgs_eq (start len : B256) :
    endOfArgs start len = (Nat.toB256 (2^256-32) &&& (len + Nat.toB256 31)) + start + Nat.toB256 256 := by
  unfold endOfArgs bytesEnd
  rw [B256.and_comm]
  apply B256.toNat_inj
  simp only [B256.toNat_add_mod, toNat_toB256', Nat.reducePow, Nat.reduceMod]
  omega

/-- The old (single-function) encoder's form of the argument area. -/
theorem encodeArgs_eq (s : Sevm) (m : Mem) (start dep params key digest idx height ptr len : B256) :
    encodeArgs s m start dep params key digest idx height ptr len =
      let m := m.write start.toNat (dep &&& Nat.toB256 (2^160-1)).toBytes
      let m := m.write (start + Nat.toB256 32).toNat params.toBytes
      let m := m.write (start + Nat.toB256 64).toNat key.toBytes
      let m := m.write (start + Nat.toB256 96).toNat digest.toBytes
      let m := m.write (start + Nat.toB256 128).toNat (idx &&& Nat.toB256 (2^64-1)).toBytes
      let m := m.write (start + Nat.toB256 160).toNat (height &&& Nat.toB256 255).toBytes
      let m := m.write (start + Nat.toB256 192).toNat (Nat.toB256 224).toBytes
      let m := m.write (start + Nat.toB256 224).toNat len.toBytes
      let m := m.write (start + Nat.toB256 256).toNat (s.data.sliceD ptr.toNat len.toNat 0)
      m.write (Nat.toB256 256 + (len + start)).toNat (Nat.toB256 0).toBytes := by
  have a1 : start + Nat.toB256 224 + Nat.toB256 32 = start + Nat.toB256 256 := by
    apply B256.toNat_inj
    simp only [B256.toNat_add_mod, toNat_toB256', Nat.reducePow, Nat.reduceMod]
    omega
  have a2 : start + Nat.toB256 224 + len + Nat.toB256 32 = Nat.toB256 256 + (len + start) := by
    apply B256.toNat_inj
    simp only [B256.toNat_add_mod, toNat_toB256', Nat.reducePow, Nat.reduceMod]
    omega
  simp only [encodeArgs, bytesImage, a1, a2]

theorem encoded {start dep params key digest idx height ptr len : B256}
    (run : SFunc.Run prog s (St b (start :: len :: ptr :: height :: idx :: digest :: key :: params :: dep :: tag :: S) M G)
      t_4b5c_c153 (.returned d)) :
    ∃ g, d = St b (endOfArgs start len :: S) (encodeArgs s M start dep params key digest idx height ptr len) g := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,tail,p⟩ := enter (k := 204) (by decide) rfl p
  obtain ⟨_,rfl⟩ := bytesEncoded tail
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

end Blanc.Lift.FlatSafeOwner
