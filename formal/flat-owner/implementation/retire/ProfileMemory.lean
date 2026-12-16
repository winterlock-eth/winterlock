import FlatV.PresenceCheck
import FlatV.RowMemory

/-! `FlatOwner._profile(id)` and `Profiles.builtinProfile(code)`: the profile is
written into fresh memory (a blank return value first, then the loaded or
constant profile), and the presence helpers write scratch memory only. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
open Flat.Storage (Profile builtinCode builtinCode_lt builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem builtin_bounds (c : Nat) :
    (builtinProfile c).adapter < 2^160 ∧ (builtinProfile c).dependency < 2^160 := by
  unfold builtinProfile
  split
  · decide
  · split <;> decide

/-- The end of `builtinProfile`: three allocations of 192 bytes, the last one
holding the constants. -/
macro "close_builtin" : tactic => `(tactic| (
    refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,⟨by omega,by omega,?_,?_,?_,?_,?_,?_,
      (builtin_bounds _).1,(builtin_bounds _).2⟩,
      St.congrStack (by simp only [List.set])⟩
    · mem_simp
    · intro i l u
      unfold mword
      mem_simp
    all_goals
      simp only [builtinProfile, ↓reduceIte, Nat.reduceEqDiff, Bool.false_eq_true]
      unfold mword
      mem_simp))

theorem builtinProfileRun {code f n : Nat} (hc : code < 256) (room : Room M f (576+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 code :: tag :: S) M G) t_3504_c186 (.returned d)) :
    ∃ m g, Room m (f+576) n ∧ Keeps M m f ∧ ProfileAt m (f+384) (builtinProfile code) ∧
      d = St b (Nat.toB256 (f+384) :: S) m g := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  pnorm [fp, List.set] at p
  simp only [mask8] at p
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · ow at p
    pnorm [fp, List.set] at p
    simp only [mask8] at p
    onorm at h1
    have c1 : ¬code = 1 := by omega
    rcases ric_branch p with ⟨h2,_,p⟩ | ⟨h2,_,p⟩
    · ow at p
      pnorm [fp, List.set] at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h2
      cases eq
      have c2 : ¬code = 2 := by omega
      have e : builtinProfile code = builtinProfile 3 := by simp only [builtinProfile, c1, c2, ↓reduceIte, Nat.reduceEqDiff]
      rw [e]
      close_builtin
    · ow at p
      pnorm [fp, List.set] at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h2
      cases eq
      have c2 : code = 2 := by omega
      subst c2
      close_builtin
  · ow at p
    pnorm [fp, List.set] at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h1
    cases eq
    have c1 : code = 1 := by omega
    subst c1
    close_builtin

/-- The six profile words at storage key `k` (`profiles[id]` with `k = mapSlot id 4`),
as `_profile` loads them: both addresses masked, the flag as one bit. -/
def tableAt (w : Nat → Nat) (k : Nat) : Profile :=
  ⟨w k % 2^160, w (k+1), w (k+2) % 2^160, w (k+3), w (k+4), decide (w (k+5) % 256 ≠ 0)⟩

/-- `_profile(id)` on storage `w`: built-in profiles from code, any other from the table. -/
def profileWord (w : Nat → Nat) (id : Nat) : Profile :=
  if builtinCode id ≠ 0 then builtinProfile (builtinCode id) else tableAt w (mapSlot id 4)

/-- Bytes `_profile` allocates: a blank return value, then the table copy (384
in all), or `builtinProfile`'s blank, `leanSphincsF()`'s (or the other
constructor's) blank and the constants (768 in all). -/
def profileSpace (id : Nat) : Nat := if builtinCode id = 0 then 384 else 768

theorem profileSpace_le (id : Nat) : 384 ≤ profileSpace id ∧ profileSpace id ≤ 768 := by
  unfold profileSpace; split <;> omega

theorem tableAt_state {a b : Devm} {x : Adr} (h : a.state = b.state) (k : Nat) :
    tableAt (sto a x) k = tableAt (sto b x) k := by
  rw [sto_state h]

theorem profileRun {id f n : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (room : Room M f (768+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1d1e_c130 (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Room m (f + profileSpace id) n ∧ Keeps M m f ∧
      ProfileAt m (f + profileSpace id - 192) (profileWord (sto b s.currentTarget) id) ∧
      d = St a (Nat.toB256 (f + profileSpace id - 192) :: S) m g := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have code := builtinCode_lt id
  have p := run.cut
  ow at p
  pnorm [fp, List.set] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun e
  clear e
  rw [Nat.mod_eq_of_lt hid] at p
  ow at p
  onorm at p
  simp only [mask8] at p
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · ow at p
    onorm at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch] at p
    pnorm [fp, List.set] at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    try onorm at h1
    try simp only [mask8] at h1
    cases eq
    have z : builtinCode id = 0 := by omega
    have sp : profileSpace id = 384 := by simp only [profileSpace, z, ↓reduceIte]
    have pw : profileWord (sto b s.currentTarget) id = tableAt (sto b s.currentTarget) (mapSlot id 4) := by
      simp only [profileWord, z, ne_eq, not_true_eq_false, ↓reduceIte]
    have e : f + 384 - 192 = f + 192 := by omega
    rw [sp, pw, e]
    have w5 : sto b s.currentTarget (mapSlot id 4 + 5) % 256 %
        115792089237316195423570985008687907853269984665640564039457584007913129639936 =
        sto b s.currentTarget (mapSlot id 4 + 5) % 256 := Nat.mod_eq_of_lt (by omega)
    refine ⟨_,_,gas,by simp only [loadState],⟨by mem_disch,?_,by omega,by omega⟩,?_,
      ⟨by omega,by omega,?_,?_,?_,?_,?_,?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩,
      St.congrStack (by simp only [List.set])⟩
    · mem_simp
    · intro i l u
      unfold mword
      mem_simp
    all_goals
      simp only [tableAt, mask160, mask8, w5, decide_eq_true_eq]
      unfold mword
      mem_simp
  · ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 186) (by decide) rfl p
    try onorm at h1
    try simp only [mask8] at h1
    have z : builtinCode id ≠ 0 := by omega
    obtain ⟨m1,g1,r1,k1,at1,rfl⟩ := builtinProfileRun (f := f+192) (n := n) (by omega)
      ⟨by mem_disch, by mem_simp, by omega, by omega⟩ e
    clear e
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have sp : profileSpace id = 768 := by simp only [profileSpace, z, ↓reduceIte]
    have pw : profileWord (sto b s.currentTarget) id = builtinProfile (builtinCode id) := by
      simp only [profileWord, z, ne_eq, not_false_eq_true, ↓reduceIte]
    have e : f + 768 - 192 = f + 192 + 384 := by omega
    rw [sp, pw, e]
    refine ⟨_,_,gas,rfl,?_,?_,at1,St.congrStack (by simp only [List.set])⟩
    · rw [show f + 768 = f + 192 + 576 by omega]
      exact r1
    · intro i l u
      rw [k1 i l (by omega)]
      unfold mword
      mem_simp

/-- The presence helper `_present(id, p)` writes scratch memory only (EXTCODECOPY
of one byte into word 0); every word from 64 on, including the free-memory
pointer and every allocation, is kept. -/
theorem presence_memory {id ptr : Nat} {q : Profile} (fork : CoveredFork s.benvStat.fork)
    (hid : id < 2^256) (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 id :: tag :: S) M G) t_1905_c131
      (.returned d)) : Scratch M d.memory := by
  obtain ⟨_,_,_,_,sc,rfl⟩ := presentIdRun fork hid wf at_ run
  exact sc

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.presence_memory
#print axioms Blanc.Lift.FlatSafeOwner.profileRun
#print axioms Blanc.Lift.FlatSafeOwner.builtinProfileRun
#print axioms Blanc.Lift.FlatSafeOwner.presentIdRun
#print axioms Blanc.Lift.FlatSafeOwner.presentRun
#print axioms Blanc.Lift.FlatSafeOwner.plainRun
#print axioms Blanc.Lift.FlatSafeOwner.presentScratch
