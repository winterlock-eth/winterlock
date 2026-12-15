import FlatV.ViewHeadEncode

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}

def abiProfile (p : Profile) :=
  toU8 (be 32 p.adapter ++ be 32 p.runtime ++ be 32 p.dependency ++
    be 32 p.dependencyRuntime ++ be 32 p.parameters ++ be 32 (if p.oneTime then 1 else 0))

private def packed (m : Mem) (p : Profile) :=
  let m := m.write 512 (Nat.toB256 p.adapter).toBytes
  let m := m.write 544 (Nat.toB256 p.runtime).toBytes
  let m := m.write 576 (Nat.toB256 p.dependency).toBytes
  let m := m.write 608 (Nat.toB256 p.dependencyRuntime).toBytes
  let m := m.write 640 (Nat.toB256 p.parameters).toBytes
  m.write 672 (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes

private theorem canonical (x : Bool) :
    B256.eqCheck (B256.eqCheck (Nat.toB256 (if x then 1 else 0)) 0) 0 =
      Nat.toB256 (if x then 1 else 0) := by cases x <;> decide

local macro "profileLoad " i:num ", " n:num ", " x:term ", " h:term : tactic => `(tactic|
  refine rx_mloadN (i' := $i) (v := Nat.toB256 $x) (n := $n) rfl
    (by simp only [Mem.size_write_word_at, *]; decide) rfl (by decide)
    (by mem_simp; exact $h) (by wroom) ?_)

local macro "profileAppend " i:num : tactic => `(tactic|
  refine rx_mstoreN (i' := $i) (n := $i) (c := 6) rfl
    (by first | assumption | simp only [Mem.size_write_word_at, *]; decide) rfl rfl ?_)

theorem encodeProfile {p : Profile} (wf : Mem.Wf M) (size : M.size = 512)
    (fp : mword M 64 = Nat.toB256 512) (fields : Config.ProfileAt M 320 p) :
    ∃ m, SFunc.RunExact prog s (St b [Nat.toB256 512,Nat.toB256 320,Nat.toB256 464,tag] M (G+218))
      t_2b3d_c128 (.returned (St b [Nat.toB256 704,tag] m G)) ∧
      m.size = 704 ∧ mword m 64 = Nat.toB256 512 ∧ (m.read 512 192).1 = abiProfile p := by
  refine ⟨packed M p,?_,?_⟩
  · owalk 9
    refine rx_mloadN (i' := 320) rfl size rfl (by decide) fields.adapter (by wroom) ?_
    refine rx_and (maskWord (by decide) fields.adapterBound) (by wroom) ?_
    owalk 1
    profileAppend 512
    owalk 3
    profileLoad 352, 544, p.runtime, fields.runtime
    owalk 3
    profileAppend 544
    owalk 4
    profileLoad 384, 576, p.dependency, fields.dependency
    refine rx_and (maskWord (by decide) fields.dependencyBound) (by wroom) ?_
    owalk 3
    profileAppend 576
    owalk 3
    profileLoad 416, 608, p.dependencyRuntime, fields.dependencyRuntime
    owalk 3
    profileAppend 608
    owalk 3
    profileLoad 448, 640, p.parameters, fields.parameters
    owalk 3
    profileAppend 640
    owalk 3
    profileLoad 480, 672, (if p.oneTime then 1 else 0), fields.oneTime
    refine rx_iszero rfl (by wroom) ?_
    refine rx_iszero (canonical p.oneTime) (by wroom) ?_
    owalk 3
    profileAppend 672
    owalk 2
    refine rx_jump (j := 6) (g := t_082b_c6) rfl ?_
    owalk 5
    exact rx_ret
  unfold packed
  refine ⟨?_,?_,?_⟩
  · simp only [Mem.size_write_word_at,size]; rfl
  · unfold mword; mem_simp; exact fp
  · mem_simp
    simp only [abiProfile,toU8_append,List.append_assoc]

end Blanc.Lift.FlatSafeOwner.Views
