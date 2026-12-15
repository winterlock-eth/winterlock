import FlatV.InitRow
import FlatV.InitRelay
import FlatV.InitComplete
import FlatV.InitStart

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Writes stamp)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (epochAt countAt installHash installHead)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {p : Profile} {tag : B256} {S : List B256}

def registrationAt (s : Sevm) (p : Profile) (pk fresh : Nat) :=
  let plan := FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk)
  let ctx := Edit.contextHash (domainWord s plan) 0 (FlatSafeOwner.Init.digest p pk) 0 1
  registrationEvents s (Nat.toB256 fresh) (Nat.toB256 ctx) (Nat.toB256 0)
    (Nat.toB256 (Edit.factHash 0 (profileHash p))) (Nat.toB256 0) (Nat.toB256 0)
    (initialFields (profileHash p) pk)

def firstRegistration (s : Sevm) (p : Profile) (pk : Nat) :=
  registrationAt s p pk (stamp s p pk)

theorem firstManager (fork : CoveredFork s.benvStat.fork)
    (room : Room M 1632 99328) (key : Edit.MemoryKey M 1440 (initialFields (profileHash p) pk))
    (bound : pk < 2^256) (before : Staged s b p pk 8) (dis : Distinct s p pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G) t_04e0_c17 (.returned d)) :
    Writes s d p pk ∧ stamp s p pk ≠ 0 ∧ FlatSafeOwner.Init.historyRoot s p pk ≠ 0 ∧
      d.stack = S ∧ Space d.memory 15000 ∧
      d.logs = b.logs ++ firstRegistration s p pk := by
  have fits : Edit.Widths (initialFields (profileHash p) pk) :=
    by constructor <;> simp [initialFields]
  have limits : ∀ i, initialFields (profileHash p) pk i < 2^256 := by
    intro i
    unfold initialFields
    split_ifs
    · exact Hk_lt _
    · exact bound
    all_goals decide
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨u,m,_,_,logs,head,packed,left,keep,epoch,nz,path⟩ :=
    Member.relayFields (f := 1632) (dest := 0) (ptr := 1440) fork ⟨wf,fp,lo,by omega⟩
      (by decide) (by decide) (by decide) key fits run
  have era : words s b 0 = 1 := before.read dis 2 rfl
  have slot : installHead 0 (words s b) = headSlot 1 0 := by rw [installHead,era]; rfl
  change words s u (installHead 0 (words s b)+1) =
    Edit.put 64 64 (words s b (installHead 0 (words s b)+1)) (countAt 0 (words s b)) at packed
  rw [slot] at packed
  obtain ⟨staged,digest,ep,ct,plan,_⟩ := firstHead before dis head packed
  have stampEq :
      Edit.bindHash 0 (Edit.contextHash (domainWord s (words s u 1)) 0
        (installHash 0 (initialFields (profileHash p) pk) (words s b))
        (epochAt 0 (words s b)) (countAt 0 (words s b)))
        (Edit.factHash 0 (profileHash p)) 0 = stamp s p pk := by
    rw [plan,digest,ep,ct]
    rfl
  unfold FlatSafeOwner.words at stampEq ep
  rw [stampEq] at nz path
  rw [ep] at epoch
  have moved := key.transport keep (by decide) (by decide)
  obtain ⟨_,written,date,stack,space,full,events⟩ :=
    Member.installFields (hp := 1632+480) (stamp := stamp s p pk) (epoch := 0)
      fork left (by decide) (by decide) (by decide) moved fits limits (Hk_lt _)
      (by decide) (by decide) epoch (by decide) path
  refine ⟨complete staged dis written full date,nz,date.nonzero,stack,space,?_⟩
  unfold FlatSafeOwner.words at plan digest ct
  rw [logs,plan,digest,ep,ct] at events
  exact events

end Blanc.Lift.Init.Member
