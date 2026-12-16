import FlatV.BuiltinAsk
import FlatV.BuiltinProfile
import FlatV.PresenceInstructions

/-! Built-in leanSPHINCS-f (code 1) in `Profiles.checkBuiltin`: the adapter's tests
(index 0, height 0, exactly 4,660 proof bytes), then one call straight to the pinned
verifier with `key || digest || proof`, answered by exactly the word one. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Memory a built-in check may allocate after its profile: the largest request
(the original leanSPHINCS ABI call with 5,684 proof bytes) and its trailing zero word. -/
def askSpace := 6000

/-- A branch whose other side returns `false` to a caller that needs `Good`. -/
macro "otrue " h:ident " with " hc:ident " using " ok:ident : tactic =>
  `(tactic| (rcases ric_branch $h with ⟨$hc, _, $h⟩ | ⟨$hc, _, $h⟩
             · ow at $h:ident
               obtain ⟨_, $h:ident⟩ := ric_jump (by decide) rfl $h
               ow at $h:ident
               obtain ⟨_, eq⟩ := ric_ret $h
               cases eq
               exact (Good.ne $ok (St.stack ..) rfl).elim))

/-- `abi.encodePacked(key, digest, proof)` (entry 154). -/
def packedImage (s : Sevm) (m : Mem) (pos len ptr digest key : B256) : Mem :=
  (((m.write pos.toNat key.toBytes).write (pos + Nat.toB256 32).toNat digest.toBytes).write
    (pos + Nat.toB256 64).toNat (s.data.sliceD ptr.toNat len.toNat 0)).write
    (Nat.toB256 64 + (len + pos)).toNat (Nat.toB256 0).toBytes

theorem packedEncoded {pos len ptr digest key : B256}
    (run : SFunc.Run prog s (St b (pos :: len :: ptr :: digest :: key :: tag :: S) M G) t_4bc4_c154
      (.returned d)) :
    ∃ g, d = St b ((Nat.toB256 64 + (len + pos)) :: S) (packedImage s M pos len ptr digest key) g := by
  have p := run.cut
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

end Blanc.Lift.FlatSafeOwner
