import FlatV.ConfigStored

/-! Successful execution of the pinned runtime at the `configure` selector: the
compiled checks, the storage effect of each branch, the survivor's manager check
after the write and the `Configured` event. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm}

/-- The enable branch: the target was not admitted in the current era, its
submitted profile was present at the state the check ran in (same storage, and
every nonempty code kept), and the writes are `_keep` and the status word. -/
structure Admission (s : Sevm) (b d : Devm) : Prop where
  fresh : ¬ admittedFlag (sto b s.currentTarget) (targetId s)
  present : ∃ observed : Devm, observed.getStor = b.getStor ∧
    (∀ x, (b.getCode x).toList ≠ [] → observed.getCode x = b.getCode x) ∧
    PresentFor observed (targetId s) (proposed s)
  write : sto d s.currentTarget = wrEnable (proposed s) (targetId s) (sto b s.currentTarget)

/-- Retirement sets the retirement byte of the target's status word; enabling is an admission. -/
def Effect (s : Sevm) (b d : Devm) : Prop :=
  if cdw s 228 = 0 then sto d s.currentTarget = wrRetire (targetId s) (sto b s.currentTarget)
  else Admission s b d

theorem configure_logged (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ Effect s b d ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧
      Manager s d (Nat.toB256 (cdw s 292)) ∧
      d.logs = b.logs ++ [configuredLog s (targetId s) (cdw s 228)] := by
  obtain ⟨auth,a,m,g,f,t,rest,raw,st,code0,la,ds,dl,room,p⟩ := path image fresh fork sel run
  have hid : targetId s < 2^256 := targetId_lt s
  have so : sto a s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun st) _)
  have state (x : Devm) (h : x.state = raw.state) : sto d s.currentTarget = sto x s.currentTarget := by
    rw [sto_state (ds.trans h.symm)]
  ow at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,p⟩
  · onorm at h
    have on : cdw s 228 ≠ 0 := by
      intro z
      rw [z] at h
      exact absurd h (by decide)
    obtain ⟨fresh',present,a1,m1,g1,sa1,la1,r1,_,p⟩ := enableGuard (n := 192 + (managerSpace + (32 + 0)))
      fork room hid p
    obtain ⟨write,code1,mgr,logs⟩ := enableWrite fork r1 hid auth.survivor auth.flag p
    have so1 : sto a1 s.currentTarget = sto b s.currentTarget := by rw [sto_state sa1, so]
    rw [so] at fresh'
    rw [so1] at write
    refine ⟨auth,?_,?_,(Manager.state ds _).mpr mgr,?_⟩
    · rw [Effect,ite_eq_right on]
      refine ⟨fresh',⟨a,st,code0,present⟩,?_⟩
      rw [state raw rfl]
      exact write
    · intro x hx
      rw [getCode_of_state ds, code1, getCode_of_state sa1]
      exact code0 x hx
    · rw [dl, logs, la1, la]
  · onorm at h
    have off : cdw s 228 = 0 := h
    have r1 : Room m f (managerSpace + (32 + 0)) := ⟨room.wf,room.free,room.low,by have := room.high; omega⟩
    obtain ⟨write,code1,mgr,logs⟩ := retire fork r1 auth.survivor auth.flag p
    rw [so] at write
    refine ⟨auth,?_,?_,(Manager.state ds _).mpr mgr,?_⟩
    · rw [Effect,ite_eq_left off,state raw rfl]
      exact write
    · intro x hx
      rw [getCode_of_state ds, code1]
      exact code0 x hx
    · rw [dl, logs, la]

theorem configure (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ Effect s b d ∧ Manager s d (Nat.toB256 (cdw s 292)) := by
  obtain ⟨auth,effect,_,mgr,_⟩ := configure_logged image fresh fork sel run
  exact ⟨auth,effect,mgr⟩

/-- The issuer is a manager before the call, the survivor after it. -/
theorem managers (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Manager s b (Nat.toB256 (cdw s 4)) ∧ Manager s d (Nat.toB256 (cdw s 292)) := by
  obtain ⟨auth,_,sur⟩ := configure image fresh fork sel run
  exact ⟨auth.manager,sur⟩

/-- Enabling: the profile reads back (a built-in one from code), the target is
admitted in the current era and not retired, and a configured profile's ID is
the hash of what `_profile` now returns. -/
theorem admission (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (on : cdw s 228 = 1) (sep : Separated (targetId s)) :
    Admission s b d ∧ Enabled s b d (targetId s) ∧ Gate s d (targetId s) ∧
      profileHash (profileWord (sto d s.currentTarget) (targetId s)) = targetId s := by
  obtain ⟨auth,w,_⟩ := configure image fresh fork sel run
  rw [Effect,ite_eq_right (by omega : cdw s 228 ≠ 0)] at w
  have enabled := stored auth.adapter auth.dependency w.write sep
  refine ⟨w,enabled,enabled.gate auth.unretired,?_⟩
  rw [enabled.profile]
  split
  · rfl
  · exact builtin_hash _ (by assumption)

/-- Retiring: the target's retirement byte is set, its admission era and every
other word are kept, and the survivor's row does not use the retired ID. -/
theorem retirement (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (off : cdw s 228 = 0) :
    sto d s.currentTarget (mapSlot (targetId s) 5) / 2^64 % 256 = 1 ∧
    sto d s.currentTarget (mapSlot (targetId s) 5) % 2^64 =
      sto b s.currentTarget (mapSlot (targetId s) 5) % 2^64 ∧
    (rowView s d (cdw s 292)).id ≠ targetId s ∧
    ∀ j, j % 2^256 ≠ mapSlot (targetId s) 5 % 2^256 → sto d s.currentTarget j = sto b s.currentTarget j := by
  obtain ⟨_,w,sur⟩ := configure image fresh fork sel run
  rw [Effect,ite_eq_left off] at w
  have fields := put_retired (sto b s.currentTarget (mapSlot (targetId s) 5))
  have word : sto d s.currentTarget (mapSlot (targetId s) 5) =
      put 64 8 (sto b s.currentTarget (mapSlot (targetId s) 5)) 1 := by
    rw [w,wrRetire,ite_eq_left rfl]
  refine ⟨by rw [word]; exact fields.1,by rw [word]; exact fields.2,?_,
    fun j ne => by rw [w,wrRetire,ite_eq_right ne]⟩
  intro same
  have unretired := sur.2.1.unretired
  rw [toNat_toB256', Nat.mod_eq_of_lt (cdw_lt ..), same, word, fields.1] at unretired
  exact absurd unretired (by decide)

end Blanc.Lift.FlatSafeOwner.Config
