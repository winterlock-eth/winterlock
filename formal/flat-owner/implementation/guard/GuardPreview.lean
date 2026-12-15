import FlatV.Registration
import FlatV.GuardBytes

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 850000

structure Allow where
  enabled : Word → Bool
  cutoff : Word → Word

instance : CoeFun Allow (fun _ => Word → Bool) := ⟨Allow.enabled⟩

/-- The same domain-separated word hashes as the owner installation proof. -/
def fact (role profile : Nat) : Word := ⟨Edit.factHash role profile,Hk_lt _⟩

def bind (prior : Word) (l : Link) : Word :=
  ⟨Edit.bindHash prior.val l.context.val l.authority.val l.acceptance.val,Hk_lt _⟩

abbrev dateHash := Edit.dateHash

def date (priorRoot stamp height : Word) : Word :=
  ⟨dateHash priorRoot.val stamp.val height.val,Hk_lt _⟩

/-- Two accumulators. The signature stamp is independent of the block.
The root authenticates the stamp and block of each successive installation. -/
structure Prefix where
  stamp : Word
  root : Word

instance : Zero Prefix := ⟨⟨0,0⟩⟩

def step (prior : Prefix) (l : Link) : Prefix :=
  let stamp := bind prior.stamp l
  ⟨stamp,date prior.root stamp l.height⟩

def allowed (allow : Allow) (l : Link) :=
  allow l.authority && (decide (l.acceptance = 0) || allow l.acceptance)

def timely (allow : Allow) (height key : Word) :=
  decide (allow.cutoff key = 0 ∨ height.val < (allow.cutoff key).val)

def within (allow : Allow) (l : Link) :=
  timely allow l.height l.authority &&
    (decide (l.acceptance = 0) || timely allow l.height l.acceptance)

/-- Each zero hash reverts. The transaction's current use is checked
separately, without applying an installation cutoff. -/
def scan (allow : Allow) (root : Word) : Prefix → List Link → Option Bool
  | prior, [] => some (decide (prior.root = root))
  | prior, l :: more =>
    if allowed allow l && within allow l then
      if (step prior l).stamp = 0 ∨ (step prior l).root = 0 then none
      else scan allow root (step prior l) more
    else some false

def preview (allow : Allow) (cap : Nat) (profile root : Word) (bs : Bytes) : Option Bool :=
  let tx := fact 5 profile.val
  if tx = 0 then none
  else if allow tx then
    if cap = 0 then some (decide (bs = []))
    else match decode cap bs with
      | none => some false
      | some links => scan allow root 0 links
  else some false

/-- Every checked stamp and dated root must be nonzero. -/
def Nonzero : Prefix → List Link → Prop
  | _, [] => True
  | prior, l :: more => ((step prior l).stamp ≠ 0 ∧ (step prior l).root ≠ 0) ∧ Nonzero (step prior l) more

variable {cap : Nat} {bs : Bytes} {allow : Allow} {profile root : Word} {prior : Prefix}
    {ls : List Link}

theorem scan_iff : scan allow root prior ls = some true ↔
    ls.all (allowed allow) = true ∧ ls.all (within allow) = true ∧
      Nonzero prior ls ∧ (ls.foldl step prior).root = root := by
  induction ls generalizing prior with
  | nil => simp [scan,Nonzero]
  | cons l rest ih =>
    rw [scan,List.all_cons,List.foldl_cons,Nonzero]
    simp only [Bool.and_eq_true]
    split <;> rename_i permit
    · split
      · grind
      · rw [ih]; grind
    · grind

theorem current_iff : preview allow 0 profile root bs = some true ↔
    fact 5 profile.val ≠ 0 ∧ allow (fact 5 profile.val) = true ∧ bs = [] := by
  unfold preview
  dsimp only
  split <;> rename_i hash
  · simp [hash]
  split <;> rename_i permit <;> simp [hash,permit]

theorem history_iff (positive : 0 < cap) : preview allow cap profile root bs = some true ↔
    fact 5 profile.val ≠ 0 ∧ allow (fact 5 profile.val) = true ∧
    ∃ links, bs = encode links ∧ links.length ≤ cap ∧ links ≠ [] ∧
      links.all (allowed allow) = true ∧ links.all (within allow) = true ∧
      Nonzero 0 links ∧ (links.foldl step 0).root = root := by
  have ne := Nat.ne_of_gt positive
  have decoded (ls : List Link) := decode_iff (cap := cap) (bs := bs) (ls := ls)
  simp only [ne,false_or] at decoded
  unfold preview
  dsimp only
  split <;> rename_i hash
  · simp [hash]
  split <;> rename_i permit
  · simp only [ne_eq,hash,not_false_eq_true,permit,true_and]
    constructor
    · cases h : decode cap bs with
      | none => simp
      | some links =>
        intro ok
        obtain ⟨bytes,size,nonempty⟩ := (decoded _).mp h
        exact ⟨links,bytes,size,nonempty,scan_iff.mp ok⟩
    · rintro ⟨links,bytes,size,nonempty,h⟩
      rw [(decoded _).mpr ⟨bytes,size,nonempty⟩]
      exact scan_iff.mpr h
  · simp [permit]

theorem bounded (maximum : cap ≤ 256)
    (yes : preview allow cap profile root bs = some true) :
    bs.length ≤ 32768 ∧ bs.length%128 = 0 := by
  cases cap with
  | zero => rw [(current_iff.mp yes).2.2]; decide
  | succ n =>
    obtain ⟨_,_,ls,rfl,size,_⟩ := (history_iff (by omega)).mp yes
    rw [encode_length]
    omega

end Blanc.Lift.FlatSafeOwner.Guard
