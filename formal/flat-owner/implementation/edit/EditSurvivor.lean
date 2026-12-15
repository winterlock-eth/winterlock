import FlatV.EditRows
import FlatV.PresenceProfile

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

/-- Both branches end at this call, after the last write and event.
The third stack item is the unsigned survivor argument. -/
theorem finishManager {x y a b1 c e f t z tag : B256}
    (fork : CoveredFork s.benvStat.fork) (bound : cdw s 324 < 2^128)
    (free : Space M managerSpace)
    (p : SFunc.RunCut prog s [] (St b (x :: y :: Nat.toB256 (cdw s 324) ::
        a :: b1 :: c :: e :: f :: t :: z :: tag :: S) M G) t_0fa5_c16 (.done (.returned d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ Manager s d (Nat.toB256 (cdw s 324)) := by
  ow at p
  obtain ⟨after,Y,_,hs,len,⟨_,check⟩,_,p⟩ := capture (k := 89) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have passed := manager_check (n := 0) bound free fork check
  have logs := silentCall (k := 89) (by decide) rfl check
  exact ⟨hs,logs,passed.1.transport hs⟩

/-- State the manager check in terms of the final live lookup. A stale
row would have zero rights. Code observations refer to the actual check. -/
def CheckedManager (s : Sevm) (d : Devm) (field : Nat) : Prop :=
  let r := lookup s d field
  r.rights.testBit 0 = true ∧ Gate s d r.id ∧
    ∃ checked, checked.getStor = d.getStor ∧ Observed s checked r.id ∧
      ProfileMatches checked (evmProfile s d r.id)

def Survivor (s : Sevm) (d : Devm) := CheckedManager s d 324

theorem Survivor.transport (h : Survivor s b) (same : d.getStor = b.getStor) :
    Survivor s d := by
  have eq : sto d s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  obtain ⟨bit,⟨era,retired⟩,checked,store,obs,profile⟩ := h
  unfold Survivor CheckedManager lookup evmProfile words
  rw [eq]
  refine ⟨bit,⟨?_,?_⟩,checked,store.trans same.symm,obs,profile⟩
  · rw [eq]
    exact era
  · rw [eq]
    exact retired

theorem manager_checked {field : Nat} (fork : CoveredFork s.benvStat.fork) (bound : cdw s field < 2^128)
    (manager : Manager s d (Nat.toB256 (cdw s field))) : CheckedManager s d field := by
  obtain ⟨checked,p,same,read,bit,active⟩ := manager
  obtain ⟨i,rfl,frame⟩ := read.result fork bound
  have eq : sto checked s.currentTarget = sto d s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  unfold words at frame
  rw [eq] at frame
  obtain ⟨rights,id,_⟩ := frame.fields
  rw [rights,manage_bit] at bit
  have fits : (lookupData (sto d s.currentTarget) (cdw s field)).id < 2^256 := by
    simp only [lookupData]
    split_ifs
    · exact sto_lt ..
    all_goals exact (by decide : (0:Nat) < 2^256)
  rw [id,toNat_toB256',Nat.mod_eq_of_lt fits] at active
  obtain ⟨⟨admitEra,unretired⟩,obs⟩ := active
  rw [eq] at admitEra unretired
  refine ⟨bit,⟨admitEra,unretired⟩,checked,same,obs,?_⟩
  obtain ⟨u,m,f,state,room,_,_,_,_,run,ok⟩ := obs
  have matchCode := (evm_profile_run fork room run ok).2.transport state
  have profile : evmProfile s checked (lookup s d field).id = evmProfile s d (lookup s d field).id := by
    unfold evmProfile words
    rw [eq]
  rw [← profile]
  exact matchCode

theorem survivor_checked (fork : CoveredFork s.benvStat.fork) (bound : cdw s 324 < 2^128)
    (manager : Manager s d (Nat.toB256 (cdw s 324))) : Survivor s d :=
  manager_checked fork bound manager

end Blanc.Lift.FlatSafeOwner.Edit
