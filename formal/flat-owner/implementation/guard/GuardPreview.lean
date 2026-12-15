import FlatV.Registration
import FlatV.GuardBytes

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 850000

abbrev Allow := Word → Bool

/-- The same domain-separated word hashes as the owner installation proof. -/
def fact (role profile : Nat) : Word := ⟨Edit.factHash role profile,Hk_lt _⟩

def bind (prior : Word) (l : Link) : Word :=
  ⟨Edit.bindHash prior.val l.context.val l.authority.val l.acceptance.val,Hk_lt _⟩

def allowed (allow : Allow) (l : Link) :=
  allow l.authority && (decide (l.acceptance = 0) || allow l.acceptance)

/-- Both Registration.require failures are represented by none.
A rejected policy returns some false. -/
def scan (allow : Allow) (stamp : Word) : Word → List Link → Option Bool
  | prior, [] => some (decide (prior = stamp))
  | prior, l :: more =>
    if allowed allow l then
      if bind prior l = 0 then none else scan allow stamp (bind prior l) more
    else some false

def preview (allow : Allow) (cap : Nat) (profile stamp : Word) (bs : Bytes) : Option Bool :=
  let tx := fact 5 profile.val
  if tx = 0 then none
  else if allow tx then
    if cap = 0 then some (decide (bs = []))
    else match decode cap bs with
      | none => some false
      | some links => scan allow stamp 0 links
  else some false

/-- Every checked prefix, including the terminal stamp, must be nonzero. -/
def Nonzero : Word → List Link → Prop
  | _, [] => True
  | prior, l :: more => bind prior l ≠ 0 ∧ Nonzero (bind prior l) more

variable {cap : Nat} {bs : Bytes} {allow : Allow} {profile stamp prior : Word}
    {ls : List Link}

theorem scan_iff : scan allow stamp prior ls = some true ↔
    ls.all (allowed allow) = true ∧ Nonzero prior ls ∧ ls.foldl bind prior = stamp := by
  induction ls generalizing prior with
  | nil => simp [scan,Nonzero]
  | cons l rest ih =>
    rw [scan,List.all_cons,List.foldl_cons,Nonzero]
    split <;> rename_i permit
    · split <;> rename_i hash <;> simp [ih,permit,hash]
    · simp [permit]

theorem current_iff : preview allow 0 profile stamp bs = some true ↔
    fact 5 profile.val ≠ 0 ∧ allow (fact 5 profile.val) = true ∧ bs = [] := by
  unfold preview
  dsimp only
  split <;> rename_i hash
  · simp [hash]
  split <;> rename_i permit <;> simp [hash,permit]

theorem history_iff (positive : 0 < cap) : preview allow cap profile stamp bs = some true ↔
    fact 5 profile.val ≠ 0 ∧ allow (fact 5 profile.val) = true ∧
    ∃ links, bs = encode links ∧ links.length ≤ cap ∧ links ≠ [] ∧
      links.all (allowed allow) = true ∧ Nonzero 0 links ∧ links.foldl bind 0 = stamp := by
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
    (yes : preview allow cap profile stamp bs = some true) :
    bs.length ≤ 24576 ∧ bs.length%96 = 0 := by
  cases cap with
  | zero => rw [(current_iff.mp yes).2.2]; decide
  | succ n =>
    obtain ⟨_,_,ls,rfl,size,_⟩ := (history_iff (by omega)).mp yes
    rw [encode_length]
    omega

end Blanc.Lift.FlatSafeOwner.Guard
