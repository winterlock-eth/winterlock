import FlatV.RowEra

/-! `Profiles.builtinProfile(code)` (entry 186): the compiler first allocates a
zeroed six-word `Profile`, then a second one holding the constant descriptor of
the built-in that `code & 0xff` names (1, 2, anything else D6) and returns the
second. Storage is not read. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Names the memory of a walk so that later steps see a variable. -/
theorem freshMem {fs : List SFunc} {sevm : Sevm} {C : List Nat} {b : Devm} {S : List B256} {m : Mem} {G : Nat}
    {f : SFunc} {r : Seg} (p : SFunc.RunCut fs sevm C (St b S m G) f r) :
    ∃ m', m = m' ∧ SFunc.RunCut fs sevm C (St b S m' G) f r := ⟨m, rfl, p⟩

/-- The six words of a profile as the struct stores them. -/
structure ProfileAt (m : Mem) (p : Nat) (q : Flat.Storage.Profile) : Prop where
  adapter : mword m p = Nat.toB256 q.adapter
  runtime : mword m (p+32) = Nat.toB256 q.runtime
  dependency : mword m (p+64) = Nat.toB256 q.dependency
  dependencyRuntime : mword m (p+96) = Nat.toB256 q.dependencyRuntime
  parameters : mword m (p+128) = Nat.toB256 q.parameters
  oneTime : mword m (p+160) = Nat.toB256 (if q.oneTime then 1 else 0)

theorem ProfileAt.keep {m m' : Mem} {p f : Nat} {q : Flat.Storage.Profile} (h : ProfileAt m p q)
    (k : Keeps m m' f) (lo : 128 ≤ p) (hi : p + 192 ≤ f) : ProfileAt m' p q :=
  ⟨(k _ lo (by omega)).trans h.adapter, (k _ (by omega) (by omega)).trans h.runtime,
    (k _ (by omega) (by omega)).trans h.dependency, (k _ (by omega) (by omega)).trans h.dependencyRuntime,
    (k _ (by omega) (by omega)).trans h.parameters, (k _ (by omega) (by omega)).trans h.oneTime⟩

/-- A zeroed struct and then a constant one, as each branch of `builtinProfile`
lays them down after the first zeroed struct. -/
theorem constStruct {m1 m : Mem} {f n : Nat} (w1 : Mem.Wf m1) (lo : 128 ≤ f) (hi : f + (576 + n) < 2^256)
    (k1 : Keeps M m1 f) {a r dp dr pa o : Nat}
    (hm : m = ((((((((((((((((m1.extend 64 32).write 64 (Nat.toB256 (f + 192 + 192)).toBytes).write (f + 192)
      (Nat.toB256 0).toBytes).write (f + 192 + 32) (Nat.toB256 0).toBytes).write (f + 192 + 64)
      (Nat.toB256 0).toBytes).write (f + 192 + 96) (Nat.toB256 0).toBytes).write (f + 192 + 128)
      (Nat.toB256 0).toBytes).write (f + 192 + 160) (Nat.toB256 0).toBytes).extend 64 32).write 64
      (Nat.toB256 (f + 192 + 192 + 192)).toBytes).write (f + 192 + 192) (Nat.toB256 a).toBytes).write
      (f + 192 + 192 + 32) (Nat.toB256 r).toBytes).write (f + 192 + 192 + 64) (Nat.toB256 dp).toBytes).write
      (f + 192 + 192 + 96) (Nat.toB256 dr).toBytes).write (f + 192 + 192 + 128) (Nat.toB256 pa).toBytes).write
      (f + 192 + 192 + 160) (Nat.toB256 o).toBytes)) :
    Room m (f + 192 + 192 + 192) n ∧ Keeps M m f ∧ mword m (f + 192 + 192) = Nat.toB256 a ∧
      mword m (f + 192 + 192 + 32) = Nat.toB256 r ∧ mword m (f + 192 + 192 + 64) = Nat.toB256 dp ∧
      mword m (f + 192 + 192 + 96) = Nat.toB256 dr ∧ mword m (f + 192 + 192 + 128) = Nat.toB256 pa ∧
      mword m (f + 192 + 192 + 160) = Nat.toB256 o := by
  refine ⟨⟨by rw [hm]; mem_disch,by rw [hm]; mem_simp,by omega,by omega⟩,k1.thenKeep ?_ le_rfl,
    by rw [hm]; unfold mword; mem_simp,by rw [hm]; unfold mword; mem_simp,by rw [hm]; unfold mword; mem_simp,
    by rw [hm]; unfold mword; mem_simp,by rw [hm]; unfold mword; mem_simp,by rw [hm]; unfold mword; mem_simp⟩
  intro i l u
  rw [hm]
  unfold mword
  mem_simp

/-- `constStruct` with the offsets added up. -/
theorem constStruct' {m1 m : Mem} {f n : Nat} (w1 : Mem.Wf m1) (lo : 128 ≤ f) (hi : f + (576 + n) < 2^256)
    (k1 : Keeps M m1 f) {q : Flat.Storage.Profile} {a r dp dr pa o : Nat}
    (hm : m = ((((((((((((((((m1.extend 64 32).write 64 (Nat.toB256 (f + 192 + 192)).toBytes).write (f + 192)
      (Nat.toB256 0).toBytes).write (f + 192 + 32) (Nat.toB256 0).toBytes).write (f + 192 + 64)
      (Nat.toB256 0).toBytes).write (f + 192 + 96) (Nat.toB256 0).toBytes).write (f + 192 + 128)
      (Nat.toB256 0).toBytes).write (f + 192 + 160) (Nat.toB256 0).toBytes).extend 64 32).write 64
      (Nat.toB256 (f + 192 + 192 + 192)).toBytes).write (f + 192 + 192) (Nat.toB256 a).toBytes).write
      (f + 192 + 192 + 32) (Nat.toB256 r).toBytes).write (f + 192 + 192 + 64) (Nat.toB256 dp).toBytes).write
      (f + 192 + 192 + 96) (Nat.toB256 dr).toBytes).write (f + 192 + 192 + 128) (Nat.toB256 pa).toBytes).write
      (f + 192 + 192 + 160) (Nat.toB256 o).toBytes))
    (ha : a = q.adapter) (hr : r = q.runtime) (hdp : dp = q.dependency) (hdr : dr = q.dependencyRuntime)
    (hpa : pa = q.parameters) (ho : o = if q.oneTime then 1 else 0) :
    Room m (f+576) n ∧ Keeps M m f ∧ ProfileAt m (f+384) q := by
  obtain ⟨room,k,wa,wr,wdp,wdr,wpa,wo⟩ := constStruct w1 lo hi k1 hm
  have e : f + 192 + 192 = f + 384 := by omega
  have e' : f + 384 + 192 = f + 576 := by omega
  rw [e] at room wa wr wdp wdr wpa wo
  rw [e'] at room
  subst ha hr hdp hdr hpa ho
  exact ⟨room,k,wa,wr,wdp,wdr,wpa,wo⟩

open Flat.Storage (builtinProfile) in
theorem builtinProfileRun {c f n : Nat} (room : Room M f (576+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 c :: tag :: S) M G) t_3504_c186 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 (f+384) :: S) m g ∧ Room m (f+576) n ∧ Keeps M m f ∧
      ProfileAt m (f+384) (builtinProfile (c % 256)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  simp only [read_snd, fp] at p
  onorm at p
  obtain ⟨m1,hm1,p⟩ := freshMem p
  have w1 : Mem.Wf m1 := by rw [← hm1]; mem_disch
  have f1 : (m1.read 64 32).1.toB256 = Nat.toB256 (f+192) := by rw [← hm1]; mem_simp
  have k1 : Keeps M m1 f := by
    intro i l u
    rw [← hm1]
    unfold mword
    mem_simp
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · ow at p
    rcases ric_branch p with ⟨h2,_,p⟩ | ⟨h2,_,p⟩
    · ow at p
      onorm at p
      simp only [read_snd, f1] at p
      onorm at p
      mem_simp at p
      onorm at p
      obtain ⟨m,hm,p⟩ := freshMem p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨g,eq⟩ := ric_ret p
      cases eq
      onorm at h1 h2
      bits
      have e1 : c % 256 ≠ 1 := by omega
      have e2 : c % 256 ≠ 2 := by omega
      have q : builtinProfile (c % 256) = builtinProfile 3 := by simp only [builtinProfile, e1, e2, if_false]; rfl
      rw [q]
      exact ⟨m,g,St.congrStack (by simp only [List.set]),
        constStruct' w1 lo hi k1 hm.symm rfl rfl rfl rfl rfl rfl⟩
    · ow at p
      onorm at p
      simp only [read_snd, f1] at p
      onorm at p
      mem_simp at p
      onorm at p
      obtain ⟨m,hm,p⟩ := freshMem p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨g,eq⟩ := ric_ret p
      cases eq
      onorm at h1 h2
      bits
      have e2 : c % 256 = 2 := by omega
      have q : builtinProfile (c % 256) = builtinProfile 2 := by rw [e2]
      rw [q]
      exact ⟨m,g,St.congrStack (by simp only [List.set]),
        constStruct' w1 lo hi k1 hm.symm rfl rfl rfl rfl rfl rfl⟩
  · ow at p
    onorm at p
    simp only [read_snd, f1] at p
    onorm at p
    mem_simp at p
    onorm at p
    obtain ⟨m,hm,p⟩ := freshMem p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    onorm at h1
    bits
    have e1 : c % 256 = 1 := by omega
    have q : builtinProfile (c % 256) = builtinProfile 1 := by rw [e1]
    rw [q]
    exact ⟨m,g,St.congrStack (by simp only [List.set]),
      constStruct' w1 lo hi k1 hm.symm rfl rfl rfl rfl rfl rfl⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.builtinProfileRun
