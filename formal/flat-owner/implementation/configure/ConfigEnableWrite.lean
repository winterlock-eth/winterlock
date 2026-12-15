import FlatV.ConfigFinish
import FlatV.ConfigWrite

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

/-- The admission write reads both the generation and the existing high
bits after the profile has been stored, even if those slots overlap. -/
def wrEnable (id : Nat) (s : Sevm) (w : Nat → Nat) (j : Nat) : Nat :=
  let w' := wrProfile s (mapSlot id 4) w
  if j % 2^256 = mapSlot id 5 % 2^256 then
    put 0 64 (w' (mapSlot id 5)) (w' 0 % 2^64)
  else w' j

theorem enableWrite (fork : CoveredFork s.benvStat.fork) (sur : cdw s 292 < 2^128)
    (space : Space M 40000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_0605_c3 (.done (.returned d))) :
    sto d s.currentTarget = wrEnable id s (sto b s.currentTarget) ∧
      Manager s d (Nat.toB256 (cdw s 292)) ∧ d.logs = b.logs ++ [configuredLog s id] := by
  have hS := fork.shanghaiOnwards
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  unfold args at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch,List.set] at p
  obtain ⟨_,u,a,p⟩ := call (k := 89) (by decide) rfl p
  obtain ⟨st,⟨g,wf',fp',lo',hi'⟩,write,_⟩ := writeProfile (n := 10000) fork
    (run := a) ⟨f,by mem_disch,by mem_simp; exact fp,lo,by omega⟩
  rw [St.self st rfl] at p
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [scratch] at p
  have mask : 115792089237316195423570985008687907853269984665640564039439137263839420088320 =
      (2^(256-64)-1)*2^64 := by decide
  have low : sto u s.currentTarget 0 % 18446744073709551616 < 2^64 := Nat.mod_lt _ (by decide)
  rw [packLow (sto_lt ..) low (by decide) mask] at p
  obtain ⟨same,mgr,events⟩ := finish (id := id) fork sur (p := p)
    ⟨g,by mem_disch,by mem_simp; exact fp',lo',hi'⟩
  have stable := silentCall (k := 89) (by decide) rfl a
  simp only [afterSstore_logs,afterSload_logs,stable] at events
  refine ⟨?_,mgr,events⟩
  funext j
  rw [sto_of_stor (congrFun same)]
  simp only [sto_afterSstore,sto_afterSload,
    Nat.mod_eq_of_lt (put_lt (sto_lt ..) low (by decide : 0+64 ≤ 256))]
  rw [write]
  rfl

end Blanc.Lift.FlatSafeOwner.Config
