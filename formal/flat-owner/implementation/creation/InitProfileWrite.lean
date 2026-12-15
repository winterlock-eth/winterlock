import FlatV.InitStorage
import FlatV.InitPlan
import FlatV.ConfigProfile

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk id : Nat} {p : Profile}

namespace ProfileWrite

theorem lookupCons (xs : List (Nat × Nat)) (j k value : Nat) :
    ((FlatSafeOwner.Init.cell k value :: xs).lookup (j % 2^256)).getD 0 =
      if j%2^256 = k%2^256 then value else (xs.lookup (j % 2^256)).getD 0 := by
  by_cases eq : j%2^256 = k%2^256
  · simp only [FlatSafeOwner.Init.cell,List.lookup_cons,eq,beq_self_eq_true,Option.getD,↓reduceIte]
  simp only [FlatSafeOwner.Init.cell,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ite_eq_right eq]

theorem packedZero (x y : B256) :
    (x ||| y &&& Nat.toB256 0) = x := by
  apply B256.toNat_inj
  rw [B256.toNat_or,B256.toNat_and,toNat_toB256',Nat.zero_mod,Nat.and_zero,Nat.or_zero]

theorem profileAddressMask {x : Nat} (small : x < 2^160) :
    1461501637330902918203684832716283019655932542975 &&& x = x := by
  rw [Nat.and_comm,and_160,Nat.mod_eq_of_lt small]

theorem separate (k i j : Nat) (a : i < 6) (b : j < 6) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

theorem base (k i : Nat) (a : i < 6) :
    (k+i) % 2^256 = k % 2^256 ↔ i = 0 := separate k i 0 a (by decide)

end ProfileWrite
open ProfileWrite

private theorem construct (wf : Mem.Wf M) (free : mword M 64 = Nat.toB256 832)
    (run : SFunc.RunCut prog s [] (St b
      [Nat.toB256 1, Nat.toB256 96, Nat.toB256 64, Nat.toB256 32, Nat.toB256 128, Nat.toB256 0,
       Nat.toB256 id, Nat.toB256 0, Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] M G)
      (tailAt 114 t_0110_c9) (.done (.halted d))) :
    ∃ m gas, Room m 960 100000 ∧ Plan m id pk ∧ SFunc.RunCut prog s [] (St b
      [Nat.toB256 767, Nat.toB256 id, Nat.toB256 0, Nat.toB256 446, Nat.toB256 0, Nat.toB256 0, Nat.toB256 832,
       Nat.toB256 452, Nat.toB256 id, Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] m gas)
      (.callNext 12 t_01be_c9) (.done (.halted d)) := by
  unfold mword at free
  ow at run
  onorm at run
  simp only [free] at run
  onorm at run
  refine ⟨_,_,⟨by mem_disch,?_,by decide,by decide⟩,?_,run⟩
  · mem_simp
  constructor <;> unfold mword <;> mem_simp

theorem writeProfile (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (free : mword M 64 = Nat.toB256 832)
    (atP : Config.ProfileAt M 384 p) (reuse : p.oneTime = false)
    (rt : p.runtime < 2^256) (dr : p.dependencyRuntime < 2^256)
    (par : p.parameters < 2^256) (empty : ∀ j, words s b j = 0)
    (run : SFunc.RunCut prog s [] (St b
      [Nat.toB256 (profileHash p), Nat.toB256 0, Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] M G) t_0110_c9 (.done (.halted d))) :
    ∃ c m gas, c.logs = b.logs ∧ (∀ j, words s c j =
        (((FlatSafeOwner.Init.cells s p pk).drop 11).lookup (j % 2^256)).getD 0) ∧
      Room m 960 100000 ∧ Plan m (profileHash p) pk ∧ SFunc.RunCut prog s [] (St c
      [Nat.toB256 767, Nat.toB256 (profileHash p), Nat.toB256 0, Nat.toB256 446, Nat.toB256 0, Nat.toB256 0, Nat.toB256 832,
       Nat.toB256 452, Nat.toB256 (profileHash p), Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] m gas)
      (.callNext 12 t_01be_c9) (.done (.halted d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨_,a,r,de,h,ps,bit,ha,hd⟩ := atP
  simp only [mword,Nat.reduceAdd,reuse,Bool.false_eq_true,↓reduceIte] at a r de h ps bit
  ow at run
  okec at run
  onorm at run
  rw [scratch] at run
  walk 100 at run
  onorm at run
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,a,r,de,h,ps,bit] at run
  onorm at run
  obtain ⟨m,gas,room,plan,rest⟩ := construct (by mem_disch) (by
    unfold mword
    mem_simp
    exact free) run
  refine ⟨_,m,gas,?_,?_,room,plan,rest⟩
  · simp only [afterSstore_logs,afterSload_logs]
  intro j
  unfold FlatSafeOwner.words at empty ⊢
  have a256 : p.adapter < 2^256 := by omega
  have d256 : p.dependency < 2^256 := by omega
  simp (disch := decide) only [profileAddressMask ha,profileAddressMask hd,sto_afterSstore,sto_afterSload,
    separate,base,Nat.reduceEqDiff,↓reduceIte,empty,packedZero,Nat.zero_mod,
    Nat.mod_eq_of_lt a256,Nat.mod_eq_of_lt d256,Nat.mod_eq_of_lt rt,
    Nat.mod_eq_of_lt dr,Nat.mod_eq_of_lt par]
  simp only [FlatSafeOwner.Init.cells,List.drop_succ_cons,List.drop_zero,lookupCons,reuse,
    Bool.false_eq_true,↓reduceIte,List.lookup_nil,Option.getD_none]

end Blanc.Lift.Init.Member
