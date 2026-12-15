import FlatV.RetireHash
import FlatV.RetireDecode
import OwnerEvm.ReturnWord

/-! Memory layout of the 320-byte row returned by the compiled helper. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A local invariant of the Solidity allocator. The slack is in bytes. -/
structure Room (m : Mem) (f n : Nat) : Prop where
  wf : Mem.Wf m
  free : (m.read 64 32).1.toB256 = Nat.toB256 f
  low : 128 ≤ f
  high : f + n < 2^256

def mword (m : Mem) (i : Nat) := (m.read i 32).1.toB256

theorem mask64 (n : Nat) : 18446744073709551615 &&& n = n % 2^64 := by
  rw [Nat.and_comm, and_64]

theorem mask8 (n : Nat) : 255 &&& n = n % 256 := by
  rw [Nat.and_comm]; exact and_8 _

def Space (m : Mem) (n : Nat) := ∃ f, Room m f n

theorem Space.weaken {m : Mem} {n k : Nat} (h : Space m n) (le : k ≤ n) : Space m k := by
  obtain ⟨f,wf,fp,lo,hi⟩ := h
  exact ⟨f,wf,fp,lo,by omega⟩

/-- No earlier allocation is overwritten. Exclude the scratch and allocator words. -/
def Keeps (a b : Mem) (f : Nat) :=
  ∀ i, 128 ≤ i → i + 32 ≤ f → mword b i = mword a i

theorem Keeps.thenKeep {a b c : Mem} {f g : Nat} (h : Keeps a b f) (j : Keeps b c g)
    (le : f ≤ g) : Keeps a c f :=
  fun i lo hi => (j i lo (by omega)).trans (h i lo hi)

def tailAt : Nat → SFunc → SFunc
  | 0, f => f
  | n+1, .next _ f | n+1, .dest f => tailAt n f
  | _, f => f

def rowTail := tailAt 84 t_0831_c74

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

def rowData (w : Nat → Nat) (k : Nat) : RowData :=
  let opts := w (k+2)
  let tag := w (k+4)
  ⟨w k,w (k+1),opts % 2^160,opts / 2^160 % 2^64,opts / 2^224 % 256,
    opts / 2^232 % 256,w (k+3),tag % 2^64,tag / 2^64 % 2^64⟩

structure RowFrame (m : Mem) (f n : Nat) (r : RowData) : Prop where
  room : Room m (f+320) n
  lo : 128 ≤ f
  ptr : mword m f = Nat.toB256 (f+128)
  stamp : mword m (f+32) = Nat.toB256 r.stamp
  era : mword m (f+64) = Nat.toB256 r.era
  epoch : mword m (f+96) = Nat.toB256 r.epoch
  id : mword m (f+128) = Nat.toB256 r.id
  material : mword m (f+160) = Nat.toB256 r.material
  scope : mword m (f+192) = Nat.toB256 r.scope
  start : mword m (f+224) = Nat.toB256 r.start
  height : mword m (f+256) = Nat.toB256 r.height
  rights : mword m (f+288) = Nat.toB256 r.rights

def rowMem (m : Mem) (f : Nat) (r : RowData) :=
  let m := (m.read 64 32).2.write 64 (Nat.toB256 (f+320)).toBytes
  let m := m.write (f+128) (Nat.toB256 r.id).toBytes
  let m := m.write (f+160) (Nat.toB256 r.material).toBytes
  let m := m.write (f+192) (Nat.toB256 r.scope).toBytes
  let m := m.write (f+224) (Nat.toB256 r.start).toBytes
  let m := m.write (f+256) (Nat.toB256 r.height).toBytes
  let m := m.write (f+288) (Nat.toB256 r.rights).toBytes
  let m := m.write f (Nat.toB256 (f+128)).toBytes
  let m := m.write (f+32) (Nat.toB256 r.stamp).toBytes
  let m := m.write (f+64) (Nat.toB256 r.era).toBytes
  m.write (f+96) (Nat.toB256 r.epoch).toBytes

theorem rowMem_keeps {f : Nat} (wf : Mem.Wf M) (r : RowData) : Keeps M (rowMem M f r) f := by
  intro i lo hi
  unfold rowMem mword
  mem_simp

theorem row_frame {f n : Nat} (room : Room M f (320+n)) (r : RowData) :
    RowFrame (rowMem M f r) f n r := by
  obtain ⟨wf,_,lo,hi⟩ := room
  unfold rowMem
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,lo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try unfold mword
  all_goals mem_simp

theorem RowFrame.scratch {m : Mem} {f n : Nat} {r : RowData}
    (h : RowFrame M f n r) (wf : Mem.Wf m)
    (same : ∀ i, 64 ≤ i → mword m i = mword M i) : RowFrame m f n r := by
  obtain ⟨a,lo,b,c,d,e,g,i,j,k,l,t⟩ := h
  exact ⟨⟨wf,(same 64 (by decide)).trans a.free,a.low,a.high⟩,lo,
    (same f (by omega)).trans b,
    (same (f+32) (by omega)).trans c,
    (same (f+64) (by omega)).trans d,
    (same (f+96) (by omega)).trans e,
    (same (f+128) (by omega)).trans g,
    (same (f+160) (by omega)).trans i,
    (same (f+192) (by omega)).trans j,
    (same (f+224) (by omega)).trans k,
    (same (f+256) (by omega)).trans l,
    (same (f+288) (by omega)).trans t⟩

end Blanc.Lift.FlatSafeOwner
