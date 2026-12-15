import FlatV.EditEnvironment

/-! The storage boundary for creation of a member. The raw image is an
ordered list of complete slot values on an empty store. There is no
assumption about the results of any getter or about unused Keccak inputs. -/
namespace Blanc.Lift.FlatSafeOwner.Init
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {d : Devm} {p : Profile} {pk : Nat} {r : Agile.Row} {v : Scheme}

def planWord (a : Reconcile.Plan) :=
  Hk (be 32 a.height ++ be 32 (rowId ⟨a.group,a.id⟩) ++
    be 32 a.verifier ++ be 32 a.pk)

def digest (p : Profile) (pk : Nat) :=
  Edit.historyHead 0 (firstGroup (profileHash p) pk)

theorem digest_bytes (p : Profile) (pk : Nat) :
    digest p pk =
      Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++
        be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 0 ++
        (be 32 (profileHash p) ++ be 32 pk ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 3)) := by
  simp only [digest,Edit.historyHead,firstGroup,Edit.historyDigest]
  rfl

def stamp (s : Sevm) (p : Profile) (pk : Nat) :=
  let domain := domainWord s (planWord (firstPlan (profileHash p) pk))
  Edit.bindHash 0 (Edit.contextHash domain 0 (digest p pk) 0 1)
    (Edit.factHash 0 (profileHash p)) 0

def historyRoot (s : Sevm) (p : Profile) (pk : Nat) :=
  Edit.dateHash 0 (stamp s p pk) s.benvStat.number

def codec (s : Sevm) (p : Profile) (pk : Nat) : Codec :=
  ⟨mapSlot,planWord,Edit.historyHead,fun _ _ _ => stamp s p pk,chainOf s⟩

def cell (slot value : Nat) := (slot % 2^256,value)

/-- Final packed words, most recent first. The profile includes its
parameters even for deployments where that word happens to be zero. -/
def cells (s : Sevm) (p : Profile) (pk : Nat) : List (Nat × Nat) :=
  let id := profileHash p
  let row := mapSlot 0 3
  let h := headSlot 1 0
  let desc := mapSlot id 4
  [cell (mapSlot 0 7) (historyRoot s p pk),
   cell (row+4) 1, cell (row+3) (stamp s p pk), cell (row+2) (3 * 2^232),
   cell (row+1) pk, cell row id,
   cell (h+1) (2^64), cell h (digest p pk),
   cell (mapSlot id 5) 1, cell 1 (planWord (firstPlan id pk)), cell 0 1,
   cell (desc+5) (if p.oneTime then 1 else 0), cell (desc+4) p.parameters,
   cell (desc+3) p.dependencyRuntime, cell (desc+2) p.dependency,
   cell (desc+1) p.runtime, cell desc p.adapter]

def Writes (s : Sevm) (d : Devm) (p : Profile) (pk : Nat) : Prop :=
  ∀ j, words s d j = ((cells s p pk).lookup (j % 2^256)).getD 0

def Distinct (s : Sevm) (p : Profile) (pk : Nat) : Prop :=
  ((cells s p pk).map Prod.fst).Nodup

def Outside (s : Sevm) (p : Profile) (pk j : Nat) : Prop :=
  j % 2^256 ∉ (cells s p pk).map Prod.fst

/-- Only the absent entries touched by this query need extra separation.
The row tag is sufficient to rule out an absent credential. -/
structure Frame (s : Sevm) (p : Profile) (pk : Nat) (r : Agile.Row) (v : Scheme) : Prop where
  named : Agile.ident v = profileHash p → v = .reusable (profileHash p)
  head : r.group ≠ 0 → ∀ i, i < 2 → Outside s p pk (headSlot 1 r.group + i)
  row : ¬ (r.group = 0 ∧ r.id = 0) → Outside s p pk (mapSlot (rowId r) 3 + 4)
  admission : Agile.ident v ≠ profileHash p → Outside s p pk (mapSlot (Agile.ident v) 5)
  tombstone : Outside s p pk (mapSlot (Agile.ident v) 6)

private theorem found {xs : List (Nat × Nat)} {k x : Nat}
    (dis : (xs.map Prod.fst).Nodup) (mem : (k,x) ∈ xs) :
    xs.lookup k = some x := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp dis
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      simp only [List.lookup_cons,beq_self_eq_true]
    have ne : k ≠ j := by
      intro h
      subst k
      exact fresh (List.mem_map.mpr ⟨_,tail,rfl⟩)
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih rest tail]

theorem Writes.read (raw : Writes s d p pk) (dis : Distinct s p pk)
    (i : Nat) {j x : Nat} (entry : (cells s p pk)[i]? = some (cell j x)) :
    words s d j = x := by
  have eq := found (xs := cells s p pk) (k := j % 2^256) (x := x)
    dis (List.mem_of_getElem? entry)
  rw [raw j,eq]
  rfl

theorem Writes.empty (raw : Writes s d p pk) {j : Nat} (away : Outside s p pk j) :
    words s d j = 0 := by
  have miss : (cells s p pk).lookup (j % 2^256) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro a h
    exact bne_iff_ne.mpr (fun eq => away (List.mem_map.mpr ⟨a,h,eq.symm⟩))
  rw [raw j,miss]
  rfl

private theorem stored_lt {j x : Nat} (eq : words s d j = x) : x < 2^256 := by
  rw [← eq]
  exact sto_lt ..

theorem stored_profile (raw : Writes s d p pk) (dis : Distinct s p pk)
    (adapterBound : p.adapter < 2^160) (dependencyBound : p.dependency < 2^160) :
    evmProfile s d (profileHash p) = p := by
  let base := mapSlot (profileHash p) 4
  have a : words s d base = p.adapter := raw.read dis 16 rfl
  have rt : words s d (base+1) = p.runtime := raw.read dis 15 rfl
  have dep : words s d (base+2) = p.dependency := raw.read dis 14 rfl
  have dr : words s d (base+3) = p.dependencyRuntime := raw.read dis 13 rfl
  have par : words s d (base+4) = p.parameters := raw.read dis 12 rfl
  have flag : words s d (base+5) = (if p.oneTime then 1 else 0) := raw.read dis 11 rfl
  simp only [evmProfile,profiles,adapter,runtime,dependency,dependencyRuntime,
    parameters,oneTime,Field.read,atOffset,Nat.add_zero]
  change Profile.mk (words s d base / 1 % 2^160) (words s d (base+1) / 1 % 2^256)
    (words s d (base+2) / 1 % 2^160) (words s d (base+3) / 1 % 2^256)
    (words s d (base+4) / 1 % 2^256) (decide (words s d (base+5) / 1 % 256 ≠ 0)) = _
  simp only [Nat.div_one,a,rt,dep,dr,par,flag,Nat.mod_eq_of_lt adapterBound,
    Nat.mod_eq_of_lt dependencyBound,Nat.mod_eq_of_lt (stored_lt rt),
    Nat.mod_eq_of_lt (stored_lt dr),Nat.mod_eq_of_lt (stored_lt par)]
  cases p with
  | mk _ _ _ _ _ bit => cases bit <;> rfl

theorem registered (raw : Writes s d p pk) (dis : Distinct s p pk)
    (adapterBound : p.adapter < 2^160) (dependencyBound : p.dependency < 2^160) :
    profileHash (evmProfile s d (profileHash p)) = profileHash p :=
  congrArg profileHash (stored_profile raw dis adapterBound dependencyBound)

theorem interprets {e : Agile.Env} (raw : Writes s d p pk) (dis : Distinct s p pk)
    (adapterBound : p.adapter < 2^160) (dependencyBound : p.dependency < 2^160)
    (hash : e.digest (profileDescriptor p) = descriptorHash (profileDescriptor p))
    (seen : ∀ u : Devm, u.getStor = d.getStor → ProfileMatches u p →
      e.observe (.reusable (profileHash p)) = observeProfile u p) :
    Edit.Interprets s d e (.reusable (profileHash p)) := by
  have eq := stored_profile raw dis adapterBound dependencyBound
  refine ⟨registered raw dis adapterBound dependencyBound,?_,?_⟩
  · simp only [Agile.ident,eq,hash]
  simp only [Agile.ident,eq]
  exact seen

theorem bootstrap_reads (raw : Writes s d p pk) (dis : Distinct s p pk)
    (reusable : p.oneTime = false) (frame : Frame s p pk r v) :
    BootstrapReads (codec s p pk) (words s d) (profileHash p) pk r v := by
  have gen : words s d 0 = 1 := raw.read dis 10 rfl
  have eraEq : era.read (words s d) = 1 := by
    change words s d 0 / 1 % 2^64 = 1
    rw [gen]
  have group (i : Nat) : groupWords (codec s p pk) (words s d) r.group i =
      words s d (headSlot 1 r.group + i) := by
    simp only [groupWords,eraEq,codec,groups,atOffset,headSlot]
  have row (i : Nat) : rowWords (codec s p pk) (words s d) r i =
      words s d (mapSlot (rowId r) 3 + i) := by
    simp only [rowWords,codec,Storage.rows,atOffset]
  have root (g : r.group = 0) (i : r.id = 0) : rowId r = 0 := by
    simp only [rowId,g,i,Nat.zero_mul,Nat.add_zero]
  refine ⟨gen,?_,rfl,?_,?_,?_,?_,?_,raw.empty frame.tombstone,?_⟩
  · have eq : words s d 1 = planWord (firstPlan (profileHash p) pk) := raw.read dis 9 rfl
    rw [Nat.mod_eq_of_lt (show words s d 1 < 2^256 from sto_lt ..)]
    exact eq
  · rw [group]
    split_ifs with same
    · rw [same,Nat.add_zero,Nat.mod_eq_of_lt (show words s d (headSlot 1 0) < 2^256 from sto_lt ..)]
      exact raw.read dis 7 rfl
    rw [raw.empty (frame.head same 0 (by decide)),Nat.zero_mod]
  · rw [group]
    split_ifs with same
    · rw [same]
      exact raw.read dis 6 rfl
    exact raw.empty (frame.head same 1 (by decide))
  · rw [row]
    split_ifs with same
    · rw [root same.1 same.2]
      exact raw.read dis 1 rfl
    exact raw.empty (frame.row same)
  · intro g i
    simp only [row,root g i,Nat.add_zero]
    have h0 : words s d (mapSlot 0 3) = profileHash p := raw.read dis 5 rfl
    have h1 : words s d (mapSlot 0 3 + 1) = pk := raw.read dis 4 rfl
    have h2 : words s d (mapSlot 0 3 + 2) = 3 * 2^232 := raw.read dis 3 rfl
    have h3 : words s d (mapSlot 0 3 + 3) = stamp s p pk := raw.read dis 2 rfl
    simp only [h0,h1,h2,h3,Nat.mod_eq_of_lt (stored_lt h0),Nat.mod_eq_of_lt (stored_lt h1),
      Nat.mod_eq_of_lt (stored_lt h3),codec,and_self]
  · split_ifs with same
    · rw [same]
      exact raw.read dis 8 rfl
    exact raw.empty (frame.admission same)
  intro same
  rw [same,atOffset]
  have flag : words s d (mapSlot (profileHash p) 4 + 5) = (if p.oneTime then 1 else 0) :=
    raw.read dis 11 rfl
  rw [reusable] at flag
  exact flag

theorem bootstrap {reads : Agile.Row → Scheme → Prop}
    (raw : Writes s d p pk) (dis : Distinct s p pk) (reusable : p.oneTime = false)
    (frames : ∀ r v, reads r v → Frame s p pk r v) :
    Rep (codec s p pk) reads (words s d) (Agile.initial (firstPlan (profileHash p) pk)) :=
  fun r v query => bootstrap_rep (bootstrap_reads raw dis reusable (frames r v query))
    (frames r v query).named

end Blanc.Lift.FlatSafeOwner.Init
