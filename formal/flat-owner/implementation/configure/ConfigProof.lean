import FlatV.ConfigPath
import FlatV.ConfigEnableGuard
import FlatV.ConfigStored
import FlatV.EditSurvivor

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

structure Admission (s : Sevm) (b d : Devm) : Prop where
  fresh : words s b (mapSlot (targetId s) 5) % 2^64 ≠ words s b 0 % 2^64
  present : ∃ observed, observed.getStor = b.getStor ∧ ProfileMatches observed (proposed s)
  write : words s d = wrEnable (targetId s) s (words s b)

def Effect (s : Sevm) (b d : Devm) :=
  if cdw s 228 = 0 then words s d = wrRetire (targetId s) (words s b) else Admission s b d

theorem configure_logged (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ Effect s b d ∧ Manager s d (Nat.toB256 (cdw s 292)) ∧
      d.logs = b.logs ++ [configuredLog s (targetId s)] := by
  obtain ⟨auth,h⟩ := path image fresh fork sel run
  refine ⟨auth,?_⟩
  rcases h with ⟨off,w,mgr,events⟩ | ⟨on,u,a,_,_,_,same,final,start,done,space,p⟩
  · rw [Effect,ite_eq_left off]
    exact ⟨w,mgr,events⟩
  rw [Effect,ite_eq_right (by omega : cdw s 228 ≠ 0)]
  obtain ⟨new,observed,v,_,_,st,check,stable,logs,room,p⟩ := enableGuard fork space p
  obtain ⟨writes,mgr,events⟩ := enableWrite fork auth.hint room p
  have eq : sto u s.currentTarget = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
  rw [eq] at new
  rw [funext (sto_of_stor (congrFun final) s.currentTarget),
    funext (sto_of_stor (congrFun (stable.trans same)) s.currentTarget)] at writes
  rw [logs,start] at events
  exact ⟨⟨new,⟨observed,st.trans same,check⟩,writes⟩,mgr.transport final.symm,done.trans events⟩

theorem configure (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ Effect s b d ∧ Manager s d (Nat.toB256 (cdw s 292)) := by
  obtain ⟨auth,effect,mgr,_⟩ := configure_logged image fresh fork sel run
  exact ⟨auth,effect,mgr⟩

theorem managers (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : CheckedManager s b 4 ∧ CheckedManager s d 292 := by
  obtain ⟨auth,_,sur⟩ := configure image fresh fork sel run
  exact ⟨manager_checked fork auth.signer auth.manager,manager_checked fork auth.hint sur⟩

theorem admission (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (on : cdw s 228 = 1) (sep : Separated (targetId s)) :
    Admission s b d ∧ Enabled s b d (targetId s) ∧ Gate s d (targetId s) ∧
      profileHash (evmProfile s d (targetId s)) = targetId s := by
  obtain ⟨auth,w,_⟩ := configure image fresh fork sel run
  rw [Effect,ite_eq_right (by omega : cdw s 228 ≠ 0)] at w
  have enabled := stored auth.adapter auth.dependency auth.oneTime w.write sep
  exact ⟨w,enabled,enabled.gate auth.live,by rw [enabled.profile]; rfl⟩

/-- The survivor cannot use the just-retired ID, even without
separation assumptions on hashed storage slots. -/
theorem retirement (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (off : cdw s 228 = 0) :
    words s d (mapSlot (targetId s) 6) % 256 = 1 ∧ (lookup s d 292).id ≠ targetId s ∧
    ∀ j, j % 2^256 ≠ mapSlot (targetId s) 6 % 2^256 → words s d j = words s b j := by
  obtain ⟨auth,w,sur⟩ := configure image fresh fork sel run
  rw [Effect,ite_eq_left off] at w
  have marked : words s d (mapSlot (targetId s) 6) % 256 = 1 := by
    rw [w,wrRetire,ite_eq_left rfl]
    exact low_put (n := 8) (by decide)
  refine ⟨marked,?_,fun j ne => by rw [w,wrRetire,ite_eq_right ne]⟩
  intro same
  have live := (manager_checked fork auth.hint sur).2.1.unretired
  rw [same] at live
  exact (by decide : (1:Nat) ≠ 0) (marked.symm.trans live)

end Blanc.Lift.FlatSafeOwner.Config
