import FlatV.InitCalls
import FlatV.EditUpdate
import FlatV.EditPack
import FlatV.RetireWrite

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner _root_.Blanc.Lift.FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 3700000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

theorem increment {x : Nat}
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 x :: tag :: S) M G) t_0ba1_c21 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (x % 2^64 + 1) :: S) M g ∧ x % 2^64 + 1 < 2^64 := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  onorm at h eq
  cases eq
  refine ⟨g,?_,?_⟩
  · have eq' : 1 + x % 2^256 % 2^64 = x % 2^64 + 1 := by omega
    rw [← eq']
    rfl
  · by_contra bad
    have e : x % 2^256 % 2^64 = 2^64-1 := by omega
    simp only [Nat.reducePow] at e
    rw [e] at h
    exact h (by decide)

private theorem lenWord (f : Nat) :
    Nat.toB256 (2^256-32 + (2^256 + (384+f) - f)) = Nat.toB256 352 := by
  rw [show 2^256-32 + (2^256 + (384+f) - f) = 2^256 + (2^256 + 352) by omega, ← toB256_mod]
  rfl

private theorem countWord {x v : Nat} (hx : x < 2^256) (hv : v < 2^64) :
    (Nat.toB256 (18446744073709551615 &&& v) * (Nat.toB256 256).bexp (Nat.toB256 8) |||
      Nat.toB256 x &&& ~~~(Nat.toB256 18446744073709551615 * (Nat.toB256 256).bexp (Nat.toB256 8))) =
        Nat.toB256 (put 64 64 x v) := by
  have swap (a b : B256) : a &&& b = b &&& a := by
    apply B256.toNat_inj
    rw [B256.toNat_and,B256.toNat_and,Nat.and_comm]
  have putWord := insert (m := 18446744073709551615) (shift := 8) (i := 64) (n := 64)
    hx hv (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [and_eq, Nat.mod_eq_of_lt (by decide : 18446744073709551615 < 2^256),
    Nat.mod_eq_of_lt (by omega : v < 2^256)] at putWord
  rw [swap (Nat.toB256 x)]
  exact putWord

theorem advance_write {dest : Nat} {fields : Nat → Nat} {ptr : Nat} {t u : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (384+(96+n)))
    (digest : kec (M.read (f+32) 352).1 = installHash dest fields (sto b s.currentTarget))
    (p : SFunc.RunCut cert.prog s [] (St b (Nat.toB256 (384+f) :: Nat.toB256 (installHead dest (sto b s.currentTarget)) ::
      Nat.toB256 ptr :: t :: u :: tag :: S) M G) t_088f_c18 (.done (.returned d))) :
    let w := sto b s.currentTarget
    Room d.memory (f+480) n ∧ Keeps M d.memory f ∧ d.stack = Nat.toB256 (f+384) :: S ∧
      HeadUpdate dest fields w (sto d s.currentTarget) ∧
      sto d s.currentTarget (installHead dest w+1) =
        put 64 64 (w (installHead dest w+1)) (countAt dest w) ∧
      HeadAt d.memory (f+384) (installHash dest fields w) (epochAt dest w) (countAt dest w) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  onorm at p
  have not31 : ~~~Nat.toB256 31 = Nat.toB256 (2^256-32) := by decide
  rw [fp,not31] at p
  onorm at p
  have sz := lenWord f
  simp only [Nat.reducePow,Nat.reduceSub] at sz
  simp only [sz,List.set] at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,digest] at p
  have ne : (installHead dest (sto b s.currentTarget)+1)%2^256 ≠ installHead dest (sto b s.currentTarget)%2^256 := by omega
  have cut (x : Nat) : x % 2^256 % 2^64 = x % 2^64 := by omega
  simp only [Nat.reducePow] at cut
  simp only [sto_afterSstore,ite_eq_right ne] at p
  simp only [mask64,Nat.reducePow,cut] at p
  obtain ⟨_,_,a,p⟩ := Member.call (k := 21) (by decide) rfl p
  obtain ⟨_,rfl,size⟩ := Member.increment a
  simp only [Nat.reducePow,Nat.mod_mod] at p size
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp only [sto_afterSstore,ite_eq_right ne] at eq
  have hx := sto_lt b s.currentTarget (installHead dest (sto b s.currentTarget)+1)
  have pack := countWord hx size
  have low : Nat.toB256 (2^256+(2^64-1)) = Nat.toB256 18446744073709551615 := by decide
  simp only [Nat.reducePow,Nat.reduceSub,Nat.reduceAdd] at low
  rw [low,pack] at eq
  mem_simp at eq
  onorm at eq
  have hash_lt : installHash dest fields (sto b s.currentTarget) < 2^256 := Hk_lt _
  have fit := put_lt (i := 64) (n := 64) hx size (by decide)
  simp only [Nat.add_comm 1, Nat.add_comm 384 f, List.set, sto_afterSstore,sto_afterSload,
    ite_eq_right ne.symm,↓reduceIte,Nat.mod_eq_of_lt hash_lt,Nat.mod_eq_of_lt fit] at eq
  cases eq
  dsimp only [St.memory,St.stack]
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_,rfl,⟨?_,?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · mem_simp
  · intro i l u
    unfold mword
    mem_simp
  · simp only [sto_St,sto_afterSload,sto_afterSstore,ite_eq_right ne.symm,↓reduceIte,Nat.mod_eq_of_lt hash_lt]
  · simp only [sto_St,sto_afterSload,sto_afterSstore,↓reduceIte,epochAt,put]
    omega
  · simp only [sto_St,sto_afterSload,sto_afterSstore,↓reduceIte,countAt,put]
    omega
  · intro i l u
    simp only [sto_St,sto_afterSload,sto_afterSstore,ite_eq_right u,ite_eq_right l]
  · simp only [sto_St,sto_afterSload,sto_afterSstore,↓reduceIte,Nat.mod_eq_of_lt fit]
    rfl
  · unfold mword
    mem_simp
  all_goals
    unfold mword
    mem_simp
    simp only [mask64,Nat.reducePow,cut,put,epochAt,countAt]
    congr 1
    omega

end Blanc.Lift.Init.Member
