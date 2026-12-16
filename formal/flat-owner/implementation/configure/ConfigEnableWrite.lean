import FlatV.ConfigEnableGuard

/-! The writes of the enable branch: `_keep(id, p)` and `status[id].admitted = era()`,
then the common tail. The era and the old status word are read after `_keep`. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Storage after enabling `id` with the submitted profile `q`. -/
def wrEnable (q : Profile) (id : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  let w' := keep q id w
  if j % 2^256 = mapSlot id 5 % 2^256 then put 0 64 (w' (mapSlot id 5)) (eraWord w') else w' j

theorem enableWrite {id survivor enable f n : Nat} {sg signer : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (192 + (managerSpace + (32+n)))) (hid : id < 2^256) (hv : survivor < 2^128)
    (he : enable < 2)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: Nat.toB256 survivor :: sg :: Nat.toB256 enable ::
      Nat.toB256 36 :: signer :: tag :: S) M G) t_058d_c4 (.done (.returned d))) :
    sto d s.currentTarget = wrEnable (proposed s) id (sto b s.currentTarget) ∧
      (∀ x, d.getCode x = b.getCode x) ∧ Manager s d (Nat.toB256 survivor) ∧
      d.logs = b.logs ++ [configuredLog s id enable] := by
  have hS := fork.shanghaiOnwards
  have p := p0
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 117) (by decide) rfl p
  obtain ⟨m1,_,rfl,r1,_,at1,_⟩ := copy room e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 118) (by decide) rfl p
  have l2 := cfgSilent (k := 118) (by decide) rfl e
  obtain ⟨u,m2,g2,rfl,sc2,lu,cu,su⟩ := writeProfile fork hid r1.wf at1 e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 112) (by decide) rfl p
  obtain ⟨a3,_,sa3,rfl⟩ := eraRun fork e
  have l3 := cfgSilent (k := 112) (by decide) rfl e
  clear e
  have ew := eraWord_pos (sto u s.currentTarget)
  ow at p
  onorm at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch, sto_state sa3] at p
  have sc := scratch_hash sc2.wf (Nat.toB256 id) (Nat.toB256 5)
  have mask : 115792089237316195423570985008687907853269984665640564039439137263839420088320 =
      (2^(256-64)-1)*2^64 := by decide
  have e64 : 18446744073709551615 &&& eraWord (sto u s.currentTarget) = eraWord (sto u s.currentTarget) := by
    rw [Nat.and_comm, and_64, Nat.mod_eq_of_lt ew.2]
  rw [e64, packLow (sto_lt ..) ew.2 (by decide) mask] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨mgr,st,logs⟩ := finish fork (sc.room (sc2.room r1)) hv he p
  refine ⟨?_,?_,(Manager.state st _).mpr mgr,?_⟩
  · funext j
    rw [sto_state st, sto_afterSstore, sto_afterSload, sto_state sa3,
      Nat.mod_eq_of_lt (put_lt (sto_lt ..) ew.2 (by decide : 0 + 64 ≤ 256)), su]
    rfl
  · intro x
    rw [getCode_of_state st, afterSstore_getCode, afterSload_getCode, getCode_of_state sa3, cu]
  · rw [logs, afterSstore_logs, afterSload_logs, show a3.logs = u.logs from l3, lu]

end Blanc.Lift.FlatSafeOwner.Config
