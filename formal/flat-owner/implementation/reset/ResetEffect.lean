import FlatV.EditLive
import FlatV.ResetEffectDefs
import FlatV.ConfigStored

/-! A reset initializes an empty group head and installs its first manager.
All separation conditions compare storage locations modulo the EVM word size. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Edit
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm}

def BaseSlot (s : Sevm) (j : Nat) :=
  j = 0 ∨ j = 1 ∨ j = mapSlot (cdw s 100) 5

structure Separated (s : Sevm) : Prop where
  admissionEra : 0 % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  admissionPlan : 1 % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  head : ∀ j, BaseSlot s j → ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256
  date : ∀ j, BaseSlot s j ∨ j = rootHead s ∨ j = rootHead s+1 →
    j % 2^256 ≠ mapSlot (cdw s 68) 7 % 2^256
  keyDate : ∀ i, i < 5 → (mapSlot (cdw s 68) 3+i) % 2^256 ≠ mapSlot (cdw s 68) 7 % 2^256
  row : ∀ j, BaseSlot s j ∨ j = rootHead s ∨ j = rootHead s+1 →
    ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 68) 3+i) % 2^256

private theorem initial (sep : Separated s) (fresh : ∀ i, i < 2 → words s b (rootHead s+i) = 0)
    (i : Nat) (hi : i < 2) : beginWords s (words s b) (rootHead s+i) = 0 := by
  have era : (rootHead s+i) % 2^256 ≠ 0 := Ne.symm (sep.head 0 (.inl rfl) i hi)
  have plan : (rootHead s+i) % 2^256 ≠ 1 := Ne.symm (sep.head 1 (.inr (.inl rfl)) i hi)
  have adm := Ne.symm (sep.head _ (.inr (.inr rfl)) i hi)
  simp only [beginWords,beginBase,ite_eq_right adm,ite_eq_right plan,ite_eq_right era,fresh i hi]

private theorem firstDigest {w : Nat → Nat}
    (loc : installHead (cdw s 68) w = rootHead s)
    (empty : ∀ i, i < 2 → w (rootHead s+i) = 0) :
    installHash (cdw s 68) (rootFields s) w = historyHead (heir s).group (newGroup s) := by
  have id : Flat.Storage.rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 := rowId_heir s
  have dig : w (rootHead s) = 0 := empty 0 (by decide)
  simp only [installHash,loc,dig,empty 1 (by decide),historyHead,historyDigest,newGroup,id]
  rfl

theorem effect (auth : Authorized s b) (applied : Applied s b d) (sep : Separated s)
    (fresh : ∀ i, i < 2 → words s b (rootHead s+i) = 0) : Effect s b d := by
  obtain ⟨u,head,nz,key,events⟩ := applied
  let w := beginWords s (words s b)
  change HeadUpdate (cdw s 68) (rootFields s) w (words s u) at head
  change rootStamp s w (words s u) (lookup s b 4).stamp (releaseFact s b) (acceptFact s) ≠ 0 at nz
  change DatedFields s u d (cdw s 68) (rootFields s)
    (rootStamp s w (words s u) (lookup s b 4).stamp (releaseFact s b) (acceptFact s))
    (epochAt (cdw s 68) w) (priorRoot s b) at key
  have first : w 0 % 2^64 = cdw s 36 := by
    simp only [w,beginWords,ite_eq_right (show 0 ≠ mapSlot (cdw s 100) 5 % 2^256 from sep.admissionEra),beginBase,Nat.zero_mod,
      Nat.zero_ne_one,↓reduceIte,Config.low_put auth.era]
  have plan : w 1 = planHash s := by
    simp only [w,beginWords,ite_eq_right sep.admissionPlan,beginBase,ite_eq_left (show 1 % 2^256 = 1 by decide)]
  have admit : w (mapSlot (cdw s 100) 5) % 2^64 = cdw s 36 := by
    simp only [w,beginWords,↓reduceIte,Config.low_put auth.era]
  have loc : installHead (cdw s 68) w = rootHead s := by
    rw [installHead,first]
    rfl
  have empty : ∀ i, i < 2 → w (rootHead s+i) = 0 := initial sep fresh
  have dig := firstDigest loc empty
  have ep : epochAt (cdw s 68) w = 0 := by rw [epochAt,loc,empty 1 (by decide),Nat.zero_mod]
  have count : countAt (cdw s 68) w = 1 := by rw [countAt,loc,empty 1 (by decide)]; rfl
  have frame (j : Nat) (away : ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256) :
      words s u j = w j := by
    apply head.other
    · rw [loc]; exact away 0 (by decide)
    · rw [loc]; exact away 1 (by decide)
  have base (j : Nat) (slot : BaseSlot s j) : words s d j = w j :=
    (key.other j (sep.row j (.inl slot)) (sep.date j (.inl slot))).trans (frame j (sep.head j slot))
  have before : words s u 0 % 2^64 = cdw s 36 := by
    rw [frame 0 (sep.head 0 (.inl rfl)),first]
  have stamp : rootStamp s w (words s u) (lookup s b 4).stamp (releaseFact s b) (acceptFact s) =
      newStamp s b := by
    dsimp only [rootStamp,newStamp]
    rw [frame 1 (sep.head 1 (.inr (.inl rfl))),plan,dig,ep,count]
  change d.logs = (b.logs ++ beginEvents s (w 0 % 2^64) (w 1)) ++
    registration s (rootStamp s w (words s u) (lookup s b 4).stamp (releaseFact s b) (acceptFact s))
      (lookup s b 4).stamp
      (contextHash (domainWord s (words s u 1)) (cdw s 68) (installHash (cdw s 68) (rootFields s) w)
        (epochAt (cdw s 68) w) (countAt (cdw s 68) w)) (releaseFact s b) (acceptFact s) at events
  rw [stamp,frame 1 (sep.head 1 (.inr (.inl rfl))),plan,first,dig,ep,count,List.append_assoc] at events
  rw [stamp] at nz key
  rw [ep] at key
  obtain ⟨h,e,c,_⟩ := head
  rw [loc,dig] at h
  rw [loc,ep] at e
  rw [loc,count] at c
  have same (j : Nat) (slot : j = rootHead s ∨ j = rootHead s+1) : words s d j = words s u j :=
    key.other j (sep.row j (.inr slot)) (sep.date j (.inr slot))
  have data := key.readBack sep.keyDate
  change sto u s.currentTarget 0 % 2^64 = cdw s 36 at before
  rw [before] at data
  obtain ⟨_,_,date⟩ := id key
  refine ⟨?_,?_,?_,?_,?_,?_,?_,data,date.root,date.nonzero,nz,events⟩
  · rw [base 0 (.inl rfl),first]
  · rw [base 1 (.inr (.inl rfl)),plan]
  · rw [base _ (.inr (.inr rfl)),admit]
  · rw [same _ (.inl rfl),h]
  · rw [same _ (.inr rfl),e]
  · rw [same _ (.inr rfl),c]
  intro j away
  have after : words s d j = words s u j := key.other j away.row away.date
  rw [after,frame j away.head]
  simp only [w,beginWords,beginBase,ite_eq_right away.admission,ite_eq_right away.plan,
    ite_eq_right away.era]

end Blanc.Lift.FlatSafeOwner.Reset
