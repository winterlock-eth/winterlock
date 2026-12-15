import FlatV.HookSlice
import FlatV.RetireHash

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

def allocate (m : Mem) (free : Nat) := (m.extend 64 32).write 64 (Nat.toB256 free).toBytes

theorem row (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_0ef6_c60 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 f :: S) (allocate M (f+128)) gas := by
  obtain ⟨_,fp,_,hi⟩ := room
  have p := run.cut
  ow at p
  obrto p with enough
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp] at eq
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

theorem key (room : Room M f (192+n))
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_0f1f_c61 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 f :: S) (allocate M (f+192)) gas := by
  obtain ⟨_,fp,_,hi⟩ := room
  have p := run.cut
  ow at p
  obrto p with enough
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp] at eq
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

theorem addressOK {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_0e95_c62 (.returned d)) :
    ∃ gas, d = St b S M gas := by
  rw [← toB256_toNat x] at run
  obtain ⟨_,rfl,_⟩ := address (B256.toNat_lt _) run
  exact ⟨_,rfl⟩

theorem byteOK {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_13bd_c64 (.returned d)) :
    ∃ gas, d = St b S M gas := by
  have p := run.cut
  ow at p
  obrto p with ok
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

theorem read64 {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_13a6_c63 (.returned d)) :
    ∃ gas v, d = St b (v :: S) (M.read x.toNat 32).2 gas := by
  have p := run.cut
  ow at p
  obrto p with ok
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,_,rfl⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Row
