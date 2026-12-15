import FlatV.InitFact
import FlatV.InitProfileWrite
import FlatV.InitReturn

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {p : Profile}

def tail (p : Profile) (pk : Nat) :=
  [Nat.toB256 (profileHash p),Nat.toB256 pk,Nat.toB256 384,
    Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation]

def Start (s : Sevm) (d : Devm) (p : Profile) (pk : Nat) (incoming : List Log) :=
  ∃ (b after : Devm) (m : Mem) (gas : Nat),
    b.logs = incoming ∧ (∀ j, words s b j = (((FlatSafeOwner.Init.cells s p pk).drop 11).lookup (j % 2^256)).getD 0) ∧
    Room m 1088 99872 ∧ Plan m (profileHash p) pk ∧ Edit.factHash 0 (profileHash p) ≠ 0 ∧
    SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: Nat.toB256 452 :: tail p pk) m gas) t_035a_c13 (.returned after) ∧
    (after.stack = tail p pk → Space after.memory 15000 →
      d.getStor = after.getStor ∧ d.logs = after.logs ∧ d.output = FlatProxy.runtime.toList)

theorem start (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (free : mword M 64 = Nat.toB256 832)
    (atP : Config.ProfileAt M 384 p) (reuse : p.oneTime = false)
    (rt : p.runtime < 2^256) (dr : p.dependencyRuntime < 2^256)
    (par : p.parameters < 2^256) (empty : ∀ j, words s b j = 0)
    (run : SFunc.RunCut prog s [] (St b
      [Nat.toB256 (profileHash p), Nat.toB256 0, Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] M G) t_0110_c9 (.done (.halted d))) :
    Start s d p pk b.logs := by
  obtain ⟨c,m,_,prior,stored,room,plan,path⟩ :=
    writeProfile fork wf free atP reuse rt dr par empty run
  obtain ⟨_,u,fact,path⟩ := Member.call (k := 12) (by decide) rfl path
  have logs := Member.silent (k:=12) (by decide) rfl fact
  obtain ⟨same,free,keep,stack,nz⟩ := bootstrapFact (n := 99872) room fact
  rw [St.self stack rfl] at path
  have hS := fork.shanghaiOnwards
  ow at path
  obtain ⟨_,after,beginRun,path⟩ := Member.call (k := 13) (by decide) rfl path
  refine ⟨u,after,u.memory,_,logs.trans prior,?_,free,?_,nz,beginRun,?_⟩
  · intro j
    exact (sto_of_stor (congrFun same) s.currentTarget j).trans (stored j)
  · obtain ⟨e,r,v,k⟩ := plan
    constructor
    all_goals rwa [keep _ (by decide) (by decide)]
  intro st sp
  rw [St.self st rfl] at path
  exact proxy_return sp path

end Blanc.Lift.Init.Member
