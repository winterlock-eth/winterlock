import FlatV.GenesisMaterial
import FlatV.GenesisRun

/-! `_head(e, group)` and `head(group)`: the stored head of a group, or group
0's computed genesis head in era 1 while its stored head is untouched. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- One step of a chain of `&&` joins whose operands are decided by the given facts. -/
syntax "flagstep " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| flagstep $p:ident [$cs,*]) =>
    `(tactic| (ow at $p:ident
               mnorm [$cs,*] at $p:ident
               obrto $p:ident with h <;> (try onorm at h) <;>
                 (try simp only [$cs,*, mask64, Nat.reducePow, ite_true, ite_false, not_true_eq_false,
                   not_false_eq_true, flag_eq_zero, not_not] at h) <;> (try exact absurd h (by decide)) <;>
                 (try (exfalso; omega))))

/-- `_created`. -/
def createdWord (w : Nat → Nat) : Nat := w 0 / 2^64 % 2^64

structure HeadWords where
  digest : Nat
  epoch : Nat
  writes : Nat

/-- `_head(e, g)` on storage `w` with genesis material `pk`. -/
def headWords (w : Nat → Nat) (pk e g : Nat) : HeadWords :=
  let k := headSlot e g
  let y := w (k+1)
  if e = 1 ∧ g = 0 ∧ y / 2^64 % 2^64 = 0 ∧ y % 2^64 = 0 ∧ createdWord w ≠ 0 then
    ⟨genesisHeadOf pk, 0, 1⟩
  else ⟨w k, y % 2^64, y / 2^64 % 2^64⟩

/-- The genesis head's epoch is 0, as stored. -/
theorem headWords_epoch (w : Nat → Nat) (pk e g : Nat) :
    (headWords w pk e g).epoch = w (headSlot e g + 1) % 2^64 := by
  unfold headWords
  dsimp only
  split
  · rename_i h
    exact h.2.2.2.1.symm
  · rfl

theorem genesisMaterial_state {a b : Devm} (h : a.state = b.state) :
    genesisMaterial s a = genesisMaterial s b := by
  unfold genesisMaterial selfCode Devm.getCode Devm.getAcct
  rw [h]

theorem genesisMaterial_load (b : Devm) (k : B256) :
    genesisMaterial s (afterSload s b k) = genesisMaterial s b :=
  genesisMaterial_state (loadState s b k)

theorem genesisMaterial_lt (s : Sevm) (b : Devm) : genesisMaterial s b < 2^256 := by
  unfold genesisMaterial
  split
  · exact B256.toNat_lt _
  · exact Nat.two_pow_pos _

theorem headWords_genesis {w : Nat → Nat} {pk e g : Nat}
    (h : e = 1 ∧ g = 0 ∧ w (headSlot e g + 1) / 2^64 % 2^64 = 0 ∧ w (headSlot e g + 1) % 2^64 = 0 ∧
      createdWord w ≠ 0) :
    headWords w pk e g = ⟨genesisHeadOf pk, 0, 1⟩ := by
  unfold headWords
  simp only [Nat.reducePow] at h ⊢
  rw [ite_eq_left h]

theorem headWords_stored {w : Nat → Nat} {pk e g : Nat}
    (h : ¬(e = 1 ∧ g = 0 ∧ w (headSlot e g + 1) / 2^64 % 2^64 = 0 ∧ w (headSlot e g + 1) % 2^64 = 0 ∧
      createdWord w ≠ 0)) :
    headWords w pk e g = ⟨w (headSlot e g), w (headSlot e g + 1) % 2^64, w (headSlot e g + 1) / 2^64 % 2^64⟩ := by
  unfold headWords
  simp only [Nat.reducePow] at h ⊢
  rw [ite_eq_right h]

/-- Closes a path that returns the stored head read into `f+96`. -/
macro "headdone " c:term " at " f:term : tactic =>
  `(tactic| (rw [headWords_stored $c]
             refine ⟨_,_,_,$f+96,$f+192,by simp only [loadState],rfl,⟨by omega,by omega,?_,?_,?_⟩,
               ⟨by mem_disch,?_,by omega,by omega⟩,by omega,by omega,?_⟩
             all_goals (try intro i lo hi)
             all_goals (try unfold mword)
             all_goals mem_simp
             all_goals (try congr 1)
             all_goals (try unfold headSlot)
             all_goals omega))

/-- A head in memory: digest, epoch and writes at `hp`. -/
structure HeadIn (m : Mem) (base free hp : Nat) (h : HeadWords) : Prop where
  lo : base ≤ hp
  hi : hp + 96 ≤ free
  digest : mword m hp = Nat.toB256 h.digest
  epoch : mword m (hp+32) = Nat.toB256 h.epoch
  writes : mword m (hp+64) = Nat.toB256 h.writes

/-- The stored head, read into memory at `f+96`. -/
theorem headRun {e g f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (4288+n))
    (he : e < 2^64) (hg : g < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 g :: Nat.toB256 e :: tag :: S) M G) t_21b3_c172 (.returned d)) :
    ∃ a m g' hp fe, a.state = b.state ∧ d = St a (Nat.toB256 hp :: S) m g' ∧
      HeadIn m f fe hp (headWords (sto b s.currentTarget) (genesisMaterial s b) e g) ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 4288 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  have he' : e % 2^64 = e := Nat.mod_eq_of_lt he
  have hg' : g % 2^64 = g := Nat.mod_eq_of_lt hg
  simp only [Nat.reducePow] at he' hg'
  mnorm [fp, List.set, scratch, mask64, he', hg', Nat.add_comm 1 (mapSlot _ _)] at p
  let w := sto b s.currentTarget
  let k := headSlot e g
  by_cases c1 : e = 1
  · subst c1
    obrto p with h
    swap
    · onorm at h
      simp at h
    by_cases c2 : g = 0
    · subst c2
      repeat' flagstep p []
      case pos.inl.inl.inl.inl =>
        ow at p
        obtain ⟨_,_,e1,p⟩ := enter (k := 142) (by decide) rfl p
        obtain ⟨a1,m1,_,sa1,sc1,rfl⟩ := genesisMaterialRun fork (by mem_disch) e1
        clear e1
        ow at p
        obtain ⟨_,_,e2,p⟩ := enter (k := 143) (by decide) rfl p
        obtain ⟨m2,_,r2,k2,h0,h1,h2,rfl⟩ :=
          genesisRun (f := f+192) (n := n) (genesisMaterial_lt _ _)
            (sc1.room ⟨by mem_disch, by mem_simp, by omega, by omega⟩) e2
        clear e2
        ow at p
        obtain ⟨gas,eq⟩ := ric_ret p
        cases eq
        have k1 : Keeps M m1 f := by
          refine Keeps.thenKeep ?_ sc1.keeps (le_refl f)
          intro i lo hi
          unfold mword
          mem_simp
        have cond : 1 = 1 ∧ 0 = 0 ∧ sto b s.currentTarget (headSlot 1 0 + 1) / 2^64 % 2^64 = 0 ∧
            sto b s.currentTarget (headSlot 1 0 + 1) % 2^64 = 0 ∧ createdWord (sto b s.currentTarget) ≠ 0 := by
          unfold createdWord headSlot
          clear p k1 sc1 k2 r2
          simp only [mask64, Nat.reducePow] at *
          refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> omega
        rw [headWords_genesis cond]
        simp only [genesisMaterial_load] at h0
        simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 r2 k2 ⊢
        refine ⟨_,_,gas,f+704,f+2336,by rw [sa1]; simp only [loadState],rfl,⟨by omega,by omega,h0,h1,h2⟩,
          ⟨r2.wf,r2.free,r2.low,by have := r2.high; omega⟩,by omega,by omega,k1.thenKeep k2 (by omega)⟩
      all_goals
        ow at p
        obtain ⟨gas,eq⟩ := ric_ret p
        cases eq
        headdone (by unfold createdWord headSlot; simp only [mask64, Nat.reducePow] at *; omega) at f
    · repeat flagstep p [c2, hg']
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      headdone (by simp [c2]) at f
  · obrto p with h
    · onorm at h
      simp only [c1] at h
    repeat flagstep p [c1]
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    headdone (by simp [c1]) at f

end Blanc.Lift.FlatSafeOwner
