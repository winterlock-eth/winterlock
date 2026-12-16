import FlatV.RowEra

/-! Memory layout of a `Row` as the compiled helpers return it: a pointer to
four header words (the key pointer, stamp, era and epoch) and a separate
six-word key. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem mod_wide (z : Nat) :
    z % 115792089237316195423570985008687907853269984665640564039457584007913129639936 % 340282366920938463463374607431768211456 = z % 340282366920938463463374607431768211456 ∧
    z % 115792089237316195423570985008687907853269984665640564039457584007913129639936 % 18446744073709551616 = z % 18446744073709551616 ∧
    z % 115792089237316195423570985008687907853269984665640564039457584007913129639936 % 256 = z % 256 := by
  omega

def Space (m : Mem) (n : Nat) := ∃ f, Room m f n

theorem Space.weaken {m : Mem} {n k : Nat} (h : Space m n) (le : k ≤ n) : Space m k := by
  obtain ⟨f,wf,fp,lo,hi⟩ := h
  exact ⟨f,wf,fp,lo,by omega⟩

structure RowData where
  id : Nat
  material : Nat
  scope : Nat
  start : Nat
  height : Nat
  rights : Nat
  stamp : Nat
  era : Nat
  epoch : Nat

def blank : RowData := ⟨0,0,0,0,0,0,0,0,0⟩

/-- `_load(row)`: the five stored words at `k = keccak(row || 3)`. Word 2 packs
scope, start, height, rights and the built-in code; word 4 holds the profile ID
only when that code is zero. -/
def loadData (w : Nat → Nat) (k : Nat) : RowData :=
  let opts := w (k+2)
  let code := opts / 2^240 % 256
  let tag := w (k+3)
  ⟨if code = 0 then w (k+4) else Flat.Storage.builtinId code, w k, opts % 2^160, opts / 2^160 % 2^64,
    opts / 2^224 % 256, opts / 2^232 % 256, w (k+1), tag % 2^64, tag / 2^64 % 2^64⟩

/-- A row at `p` whose key lies at `q`, both allocated in `[base, free)`. -/
structure RowAt (m : Mem) (base free p q : Nat) (r : RowData) : Prop where
  lo : base ≤ p
  hi : p + 128 ≤ free
  qlo : base ≤ q
  qhi : q + 192 ≤ free
  ptr : mword m p = Nat.toB256 q
  stamp : mword m (p+32) = Nat.toB256 r.stamp
  era : mword m (p+64) = Nat.toB256 r.era
  epoch : mword m (p+96) = Nat.toB256 r.epoch
  id : mword m q = Nat.toB256 r.id
  material : mword m (q+32) = Nat.toB256 r.material
  scope : mword m (q+64) = Nat.toB256 r.scope
  start : mword m (q+96) = Nat.toB256 r.start
  height : mword m (q+128) = Nat.toB256 r.height
  rights : mword m (q+160) = Nat.toB256 r.rights

theorem RowAt.keep {m m' : Mem} {base free p q : Nat} {r : RowData}
    (h : RowAt m base free p q r) (low : 128 ≤ base) (keep : Keeps m m' free) :
    RowAt m' base free p q r := by
  obtain ⟨lo,hi,qlo,qhi,a,b,c,d,e,f,g,i,j,k⟩ := h
  exact ⟨lo,hi,qlo,qhi,(keep _ (by omega) (by omega)).trans a,(keep _ (by omega) (by omega)).trans b,
    (keep _ (by omega) (by omega)).trans c,(keep _ (by omega) (by omega)).trans d,
    (keep _ (by omega) (by omega)).trans e,(keep _ (by omega) (by omega)).trans f,
    (keep _ (by omega) (by omega)).trans g,(keep _ (by omega) (by omega)).trans i,
    (keep _ (by omega) (by omega)).trans j,(keep _ (by omega) (by omega)).trans k⟩

theorem RowAt.widen {m : Mem} {base base' free free' p q : Nat} {r : RowData}
    (h : RowAt m base free p q r) (lo : base' ≤ base) (hi : free ≤ free') : RowAt m base' free' p q r :=
  {h with lo := by have := h.lo; omega, hi := by have := h.hi; omega,
          qlo := by have := h.qlo; omega, qhi := by have := h.qhi; omega}

end Blanc.Lift.FlatSafeOwner
