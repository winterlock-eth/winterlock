import FlatV.BuildAdvanceRead
import FlatV.InitHead

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner FlatSafeOwner.Edit
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct digest planWord)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile}

/-- The first head always starts with an empty counter. The forward walk
provides the gas bound and the inverse lemma identifies the exact writes. -/
theorem build_advance (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1632) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1632)
    (key : MemoryKey M 1440 (initialFields (profileHash p) pk))
    (before : Staged s b p pk 7) (dis : Distinct s p pk)
    (pin : Pinned b) (len : S.length ≤ 24) (gas : 70000 ≤ G) :
    ∃ c m g, 65000+g ≥ G ∧ m.size = 2208 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2208 ∧
      Keeps M m 1632 ∧ Pinned c ∧ mword m 2112 = Nat.toB256 (digest p pk) ∧
      mword m 2144 = Nat.toB256 0 ∧ mword m 2176 = Nat.toB256 1 ∧
      words s c 1 = planWord (firstPlan (profileHash p) pk) ∧
      SFunc.RunExact cert.prog s (St b (Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G)
        t_07fc_c18 (.returned (St c (Nat.toB256 2112 :: S) m g)) := by
  have fits : Widths (initialFields (profileHash p) pk) := by
    constructor <;> simp [initialFields]
  have era : words s b 0 = 1 := before.read dis 2 rfl
  have slot : installHead 0 (words s b) = headSlot 1 0 := by rw [installHead,era]; rfl
  have blank : words s b (installHead 0 (words s b)+1) = 0 := by
    rw [slot]
    exact before.unwritten dis 5 rfl
  obtain ⟨_,⟨c,m,g,left,sz,pin',rfl⟩,run⟩ := advance_reaches (tag := tag)
    fork write size wf fp key fits blank pin len gas
  obtain ⟨room,keep,_,head,packed,atHead⟩ := advanceFields (dest := 0) (f := 1632) (n := 0)
    fork ⟨wf,fp,by decide,by decide⟩ (by decide) (by decide) (by decide) key fits (erase_exact run)
  change words s c (installHead 0 (words s b)+1) =
    put 64 64 (words s b (installHead 0 (words s b)+1)) (countAt 0 (words s b)) at packed
  rw [slot] at packed
  obtain ⟨_,hash,ep,ct,plan,_⟩ := firstHead (u := c) before dis head packed
  unfold FlatSafeOwner.words at hash ep ct
  rw [hash,ep,ct] at atHead
  exact ⟨c,m,g,left,sz,room.wf,room.free,keep,pin',atHead.digestWord,atHead.epochWord,
    atHead.countWord,plan,run⟩

end Blanc.Lift.Init.Member
