import FlatV.InitBegin

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (cells cell Distinct planWord digest)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (put epochAt countAt installHash installHead HeadUpdate)
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b u : Devm} {pk n j x : Nat} {p : Profile}

theorem Staged.read (before : Staged s b p pk n) (dis : Distinct s p pk)
    (i : Nat) (entry : ((cells s p pk).drop n)[i]? = some (cell j x)) : words s b j = x := by
  have nd : (((cells s p pk).drop n).map Prod.fst).Nodup := by
    rw [List.map_drop]
    exact List.Pairwise.drop dis
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (List.mem_of_getElem? entry)
  rw [eq,List.map_append,List.map_cons] at nd
  have found : ((cells s p pk).drop n).lookup (j % 2^256) = some x := by
    refine List.lookup_eq_some_iff.mpr ⟨l,r,eq,?_⟩
    intro a h
    apply bne_iff_ne.mpr
    exact Ne.symm (List.Pairwise.rel_of_mem_append nd
      (List.mem_map.mpr ⟨a,h,rfl⟩) List.mem_cons_self)
  rw [before j,found]
  rfl

theorem Staged.unwritten (before : Staged s b p pk n) (dis : Distinct s p pk)
    (i : Nat) (entry : (((cells s p pk).take n).map Prod.fst)[i]? = some (j % 2^256)) :
    words s b j = 0 := by
  have first := List.mem_of_getElem? entry
  rw [List.map_take] at first
  have empty : ((cells s p pk).drop n).lookup (j % 2^256) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro a h
    have later : a.1 ∈ ((cells s p pk).map Prod.fst).drop n := by
      rw [← List.map_drop]
      exact List.mem_map.mpr ⟨a,h,rfl⟩
    exact bne_iff_ne.mpr (List.Pairwise.rel_of_mem_take_of_mem_drop dis first later)
  rw [before j,empty]
  rfl

theorem slot_mod (s : Sevm) (b : Devm) (j : Nat) : words s b (j % 2^256) = words s b j := by
  simp only [FlatSafeOwner.words,sto,toB256_mod]

theorem Staged.extend {m : Nat} {xs : List (Nat × Nat)}
    (before : Staged s b p pk n)
    (eq : (cells s p pk).drop m = xs ++ (cells s p pk).drop n)
    (hit : ∀ a ∈ xs, words s u a.1 = a.2)
    (other : ∀ i, i%2^256 ∉ xs.map Prod.fst → words s u i = words s b i) : Staged s u p pk m := by
  intro i
  rw [eq,List.lookup_append]
  cases h : xs.lookup (i%2^256) with
  | none =>
    apply (other i ?_).trans (before i)
    intro member
    obtain ⟨a,ha,atI⟩ := List.mem_map.mp member
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h a ha)) atI.symm
  | some value =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have val := hit (i%2^256,value) (List.mem_iff_append.mpr ⟨l,r,eq⟩)
    exact (slot_mod s u i).symm.trans val

private theorem initialDigest (id pk : Nat) :
    Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++
      be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ Edit.fieldBytes (initialFields id pk)) =
        Edit.historyHead 0 (firstGroup id pk) := by
  rfl

theorem firstHead (before : Staged s b p pk 8) (dis : Distinct s p pk)
    (written : HeadUpdate 0 (initialFields (profileHash p) pk) (words s b) (words s u))
    (full : words s u (headSlot 1 0 + 1) = put 64 64 (words s b (headSlot 1 0 + 1)) (countAt 0 (words s b))) :
    Staged s u p pk 6 ∧ installHash 0 (initialFields (profileHash p) pk) (words s b) = digest p pk ∧
      epochAt 0 (words s b) = 0 ∧ countAt 0 (words s b) = 1 ∧
      words s u 1 = planWord (firstPlan (profileHash p) pk) ∧ words s u 0 = 1 := by
  have era : words s b 0 = 1 := before.read dis 2 rfl
  have slot : installHead 0 (words s b) = headSlot 1 0 := by rw [installHead,era]; rfl
  have empty : words s b (headSlot 1 0) = 0 := before.unwritten dis 7 rfl
  have blank : words s b (headSlot 1 0 + 1) = 0 := before.unwritten dis 6 rfl
  have hash : installHash 0 (initialFields (profileHash p) pk) (words s b) = digest p pk := by
    simp only [installHash,slot,empty,blank,Nat.zero_mod,Nat.zero_div,FlatSafeOwner.Init.digest]
    exact initialDigest _ _
  have ep : epochAt 0 (words s b) = 0 := by rw [epochAt,slot,blank]; rfl
  have count : countAt 0 (words s b) = 1 := by rw [countAt,slot,blank]; rfl
  rw [count,blank] at full
  have head : words s u (headSlot 1 0) = digest p pk := by rw [← slot,written.digest,hash]
  have counter : words s u (headSlot 1 0 + 1) = 2^64 := full
  have st : Staged s u p pk 6 := by
    apply before.extend (xs := [cell (headSlot 1 0 + 1) (2^64),cell (headSlot 1 0) (digest p pk)]) rfl
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> simp only [cell,slot_mod,counter,head]
    intro i miss
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or,cell] at miss
    apply written.other i <;> rw [slot]
    · exact miss.2
    exact miss.1
  exact ⟨st,hash,ep,count,st.read dis 3 rfl,st.read dis 4 rfl⟩

end Blanc.Lift.Init.Member
