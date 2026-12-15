import FlatV.HookPin
import FlatV.HookGetter

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G nonce threshold : Nat} {tag : B256} {S : List B256}

private theorem product
    (run : SFunc.Run prog s (St b (Nat.toB256 65 :: Nat.toB256 threshold :: tag :: S) M G)
      t_0f53_c29 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (65*threshold) :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with valid
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [mul_eq,Nat.mul_comm threshold]
  exact ⟨_,rfl⟩

private theorem start
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 threshold :: Nat.toB256 0 :: Nat.toB256 nonce ::
      Nat.toB256 (length s) :: Nat.toB256 (offset s) :: tag :: S) M G) t_063e_c47 (.done (.returned d))) :
    ∃ gas, SFunc.RunCut prog s [] (St b (headers 0 (65*threshold) (65*threshold) nonce
      (length s) (offset s) tag S) M gas) t_064e_c47 (.done (.returned d)) := by
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=29) (by decide) rfl p
  obtain ⟨_,rfl⟩ := product a
  obtain ⟨_,p⟩ := ric_dest p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_swap rfl step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_pop step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_dup rfl step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_push step
  exact ⟨_,p⟩

def bundle (s : Sevm) := s.data.sliceD (offset s) (length s) 0

def Counted (s : Sevm) (nonce : Nat) (x : Bundle.Part) :=
  x.owner < 2^160 ∧
  x.envelope = (s.data.drop (offset s+(x.offset+32))).take x.envelope.length ∧
  ∃ (before after : Devm) (mem : Mem) (gas : Nat) (tail : List B256),
    CodeMatches before (Nat.toB256 x.owner).toAdr (Nat.toB256 ownerRuntime) ∧
    SFunc.Run prog s (St before (Nat.toB256 nonce :: Nat.toB256 x.envelope.length ::
      Nat.toB256 (offset s+(x.offset+32)) :: Nat.toB256 x.owner :: Nat.toB256 1935 :: tail) mem gas)
      t_08a3_c36 (.returned after)

/-- Both Safe releases check the fixed header length before the hook.
The only external call premise concerns the two Safe getter answers. -/
theorem checkTransaction (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (replies : Replies s b nonce threshold) (fixed : 65*threshold ≤ length s) :
    s.caller.toB256.toNat = account ∧ offset s + length s ≤ s.data.length ∧
    ∃ xs, Bundle.guardParts (bundle s) threshold 0 (65*threshold) = some xs ∧
      Bundle.safeParts (bundle s) (65*threshold) threshold 0 = some xs ∧
      xs.length = threshold ∧ Bundle.packed (length s) (65*threshold) xs ∧
      ∀ x ∈ xs, Counted s nonce x := by
  obtain ⟨ptr,small,span,caller,_,_,_,_,_,room,ran⟩ := entry image fresh sel run
  obtain ⟨_,_,_,same,left,p⟩ := getNonce fork replies room ran
  obtain ⟨_,_,_,_,_,p⟩ := getThreshold fork replies same left p
  obtain ⟨_,p⟩ := start p
  obtain ⟨xs,parsed,safe,count,packed,all⟩ := fromLoop fork small ptr span fixed p
  refine ⟨caller,span,xs,parsed,safe,count,packed,?_⟩
  intro x hx
  obtain ⟨addr,bytes,_,_,_,_,_,invoked⟩ := all x hx
  exact ⟨addr,bytes,_,_,_,_,_,codePin addr fork invoked,invoked⟩

end Blanc.Lift.FlatTransactionGuard.Hook
