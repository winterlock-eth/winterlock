import FlatV.TagAdvance

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {w w' : Flat.Storage.Words}

/-- Choose just the (era, group) pairs to be inspected in later resets.
Each unstarted group needs two words. -/
def Future (heads : Nat → Nat → Prop) (w : Flat.Storage.Words) : Prop :=
  ∀ n g, heads n g → era.read w < n → ∀ i, i < 2 → w (headSlot n g + i) = 0

def Away (heads : Nat → Nat → Prop) (n : Nat) (apart : Nat → Prop) : Prop :=
  ∀ t g, heads t g → n < t → ∀ i, i < 2 → apart (headSlot t g + i)

theorem Future.initial {p : Profile} {pk : Nat} (raw : Init.Writes s d p pk)
    (dis : Init.Distinct s p pk) (sep : Away heads 1 (Init.Outside s p pk)) :
    Future heads (words s d) := by
  have generation : era.read (words s d) = 1 := by
    have one : words s d 0 = 1 := raw.read dis 10 rfl
    simp [era,Field.read,one]
  intro t g pair later i hi
  rw [generation] at later
  exact raw.empty (sep t g pair later i hi)

theorem Future.keep (pre : Future heads w) (grows : era.read w ≤ era.read w')
    {apart : Nat → Prop} (sep : Away heads (era.read w') apart)
    (same : ∀ i, apart i → w' i = w i) : Future heads w' := by
  intro t g pair later i hi
  exact (same _ (sep t g pair later i hi)).trans (pre _ _ pair (lt_of_le_of_lt grows later) i hi)

/-- Layout assumptions are needed only for later eras. A reset is free to
write the group it is initializing. -/
structure FutureLayout (s : Sevm) (b : Devm) (heads : Nat → Nat → Prop) : Prop where
  config : cdw s 0 / 2^224 = Config.selector → Away heads (era.read (words s b)) (Config.Untouched s)
  edit : cdw s 0 / 2^224 = Edit.selector → Away heads (era.read (words s b)) (Edit.Untouched s b)
  reset : cdw s 0 / 2^224 = Reset.selector → Away heads (cdw s 36) (Reset.Untouched s)
  retire : cdw s 0 / 2^224 = retireSelector → Away heads (era.read (words s b)) (Apart (slotOf s b))

theorem Future.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads) (sep : FutureLayout s b heads)
    (before : Future heads (words s b)) (result : All.Result s b d c m e reads) :
    Future heads (words s d) := by
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      have ctx := checks.configure sel
      have effect := (Config.configure image fresh fork sel run).2.1
      have gen : era.read (words s d) = era.read (words s b) := by
        simp only [Field.read,era,effect.other 0 (ctx.frames _ _ ctx.cover).era]
      exact before.keep gen.ge (gen.symm ▸ sep.config sel) effect.other
    | edit sel _ _ =>
      have ctx := checks.edit sel
      have effect := Edit.edit_head image fresh fork sel ctx.sep run
      exact before.keep effect.era_eq.ge (effect.era_eq.symm ▸ sep.edit sel) effect.frame
    | reset sel =>
      have ctx := checks.reset sel
      obtain ⟨auth,_,_,applied,_⟩ := Reset.reset image fresh fork sel run
      have post := Reset.effect auth applied ctx.sep ctx.blank
      have gen : era.read (words s d) = cdw s 36 := by
        change words s d 0 / 1 % 2^64 = _
        rw [Nat.div_one,post.era]
      refine before.keep ?_ (gen.symm ▸ sep.reset sel) post.other
      rw [gen]
      change words s b 0 / 1 % 2^64 ≤ _
      rw [Nat.div_one]
      exact auth.advance.le
    | retire sel g =>
      have ctx := checks.retire sel
      obtain ⟨_,_,step,_⟩ := All.retire_step image fresh fork sel run ctx
      obtain ⟨k,found,_⟩ := Agile.issuer_active step
      obtain ⟨_,cover⟩ := ctx.source.row
      have a := ctx.layout k _ found _ _ cover
      have call := (retire_checked image fresh fork sel run).1
      have gen := call.era_eq a.eraSlot
      exact before.keep gen.ge (gen.symm ▸ sep.retire sel) (fun i h => call.writes.other i h.1 h.2)
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact before
end Blanc.Lift.FlatSafeOwner
