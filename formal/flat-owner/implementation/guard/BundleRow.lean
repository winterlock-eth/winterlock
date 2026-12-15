import FlatV.PresenceInstructions
import Blanc.Lift.StaticCall
import FlatV.BundleFields
import FlatV.GuardPreview

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

structure Live where
  profile : Guard.Word
  stamp : Guard.Word
  root : Guard.Word

def rowInput (id : Nat) : Bytes := [0x49,0xdd,0x85,0x10] ++ toU8 (be 32 id)

def historyInput (id : Nat) : Bytes := [0x69,0x76,0xcb,0x67] ++ toU8 (be 32 id)

/-- The only two rowAt words the guard uses, at ABI offsets 0 and 192. -/
structure RowOutput (out : Bytes) (live : Live) : Prop where
  size : out.length = 288
  profile : Bytes.toB256 (out.sliceD 0 32 0) = Nat.toB256 live.profile.val
  stamp : Bytes.toB256 (out.sliceD 192 32 0) = Nat.toB256 live.stamp.val

/-- Successful STATICCALLs preserve storage and every pre-existing
nonempty code image. The latter suffices for confirmed Safe owners. -/
structure StableFrame (before after : Devm) : Prop where
  stor : after.getStor = before.getStor
  code : ∀ a, (before.getCode a).toList ≠ [] → after.getCode a = before.getCode a

theorem StableFrame.trans {a b c : Devm} (first : StableFrame a b) (second : StableFrame b c) :
    StableFrame a c := by
  refine ⟨second.stor.trans first.stor,fun addr nz => ?_⟩
  have eq := first.code addr nz
  exact (second.code addr (by rw [eq]; exact nz)).trans eq

theorem StableFrame.of_state {a b : Devm} (same : b.state = a.state) : StableFrame a b := by
  constructor
  · funext addr
    simp only [Devm.getStor,Devm.getAcct,same]
  intro addr _
  simp only [Devm.getCode,Devm.getAcct,same]

/-- The owner word is in one of the threshold fixed headers.
Counting from the end matches the guard loop's remaining vote count. -/
def Header (s : Sevm) (base threshold owner : Nat) :=
  ∃ i j, i + 65*(j+1) = 65*threshold ∧ owner = cdw s (base+i)

/-- Both getter obligations use the same threshold headers, runtime
pin and initial storage snapshot. The member theorem below each owner
accessor discharges it from execution of the forwarding bytecode. -/
def ReadAnswers (s : Sevm) (initial : Devm) (pin base threshold : Nat) (rows : Nat → Nat → Live)
    (input : Nat → Bytes) (output : Bytes → Live → Prop) :=
  ∀ (u : Devm) (owner id : Nat), StableFrame initial u → owner < 2^160 → id < 2^128 →
    Header s base threshold owner → CodeMatches u (Nat.toB256 owner).toAdr (Nat.toB256 pin) →
    ∀ out, StaticAnswered s u (Nat.toB256 owner).toAdr (input id) out →
      output out (rows owner id)

def Answers (s : Sevm) (initial : Devm) (pin base threshold : Nat) (rows : Nat → Nat → Live) :=
  ReadAnswers s initial pin base threshold rows rowInput RowOutput

/-- History mode additionally reads historyRoot at the same address and row. -/
def HistoryAnswers (s : Sevm) (initial : Devm) (pin base threshold : Nat) (rows : Nat → Nat → Live) :=
  ReadAnswers s initial pin base threshold rows historyInput (fun bs live => bs = toU8 (be 32 live.root.val))

/-- A successful policy check at a counted owner, with the original
storage snapshot and the allowance mapping read from the guard. -/
structure Verified (initial : Devm) (allow : Guard.Allow) (cap : Nat) (rows : Nat → Nat → Live)
    (x : Part) (before : Devm) : Prop where
  unchanged : StableFrame initial before
  active : (rows x.owner (row x)).stamp ≠ 0
  approved : let r := rows x.owner (row x)
             Guard.preview allow cap r.profile r.root (evidence x) = some true

end Blanc.Lift.FlatSafeOwner.Bundle
