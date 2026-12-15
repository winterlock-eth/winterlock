import FlatV.HookPin
import FlatV.HookGetter
import FlatV.HookTransaction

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

def position (s : Sevm) (x : Bundle.Part) := offset s + (x.offset+32)

def evidenceAt (s : Sevm) (x : Bundle.Part) := position s x + (416+Bundle.proofSize x)

private theorem evidenceBytes {x : Bundle.Part} (span : position s x + x.envelope.length ≤ s.data.length)
    (bytes : x.envelope = (s.data.drop (position s x)).take x.envelope.length)
    (fit : 416 + Bundle.proofSize x ≤ x.envelope.length) :
    evidenceAt s x + (Bundle.evidence x).length ≤ s.data.length ∧
    Bundle.evidence x = s.data.sliceD (evidenceAt s x) (Bundle.evidence x).length 0 := by
  rw [Bundle.evidence,List.length_drop,evidenceAt]
  refine ⟨by omega,?_⟩
  rw [List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]
  exact (congrArg (List.drop (416+Bundle.proofSize x)) bytes).trans
    (by rw [List.drop_take,List.drop_drop])

def ReachedRow (s : Sevm) (nonce : Nat) (x : Bundle.Part) (before : Devm) :=
  evidenceAt s x + (Bundle.evidence x).length ≤ s.data.length ∧
  Bundle.evidence x = s.data.sliceD (evidenceAt s x) (Bundle.evidence x).length 0 ∧
  ∃ (after : Devm) (mem : Mem) (gas : Nat) (tail : List B256),
    SFunc.Run prog s (St before (Nat.toB256 nonce :: Nat.toB256 x.envelope.length ::
      Nat.toB256 (offset s+(x.offset+32)) :: Nat.toB256 x.owner :: Nat.toB256 1935 :: tail) mem gas)
      t_08a3_c36 (.returned after) ∧
    ∃ (seen : Devm) (g : Nat), seen.state = before.state ∧
      SFunc.RunCut prog s [] (St seen
        (Nat.toB256 (Bundle.evidence x).length ::
          Nat.toB256 (offset s+(x.offset+32)+(416+Bundle.proofSize x)) ::
          Nat.toB256 (Bundle.lane x) :: Nat.toB256 (Bundle.row x) :: Nat.toB256 nonce ::
          Nat.toB256 x.envelope.length :: Nat.toB256 (offset s+(x.offset+32)) ::
          Nat.toB256 x.owner :: Nat.toB256 1935 :: tail) mem g)
        t_09ae_c9 (.done (.returned after))

def Counted (s : Sevm) (nonce : Nat) (x : Bundle.Part) :=
  Bundle.Split x nonce ∧ x.owner < 2^160 ∧
  x.envelope = (s.data.drop (offset s+(x.offset+32))).take x.envelope.length ∧
  ∃ before, CodeMatches before (Nat.toB256 x.owner).toAdr (Nat.toB256 ownerRuntime) ∧
    ReachedRow s nonce x before

private theorem counted {x : Bundle.Part}
    (fork : CoveredFork s.benvStat.fork) (small : length s < 2^64) (ptr : offset s < 2^66)
    (span : offset s + length s ≤ s.data.length) (hn : nonce+1 < 2^256)
    (saw : Saw s nonce (offset s) (length s) x) : Counted s nonce x := by
  obtain ⟨addr,fit,bytes,_,_,_,_,_,invoked⟩ := saw
  obtain ⟨pin,u,_,same,p⟩ := codePin addr fork invoked
  let pos := offset s + (x.offset+32)
  have size : pos + x.envelope.length ≤ s.data.length := by unfold pos; omega
  obtain ⟨row,lane,bound,proof,signed,gas,p⟩ :=
    Envelope.transaction (pos:=pos) (by unfold pos; omega) (by omega) (by omega) p
  have r : Bundle.row x = Envelope.row s pos := by
    simpa only [Bundle.row,Envelope.row,Nat.add_zero] using wordAt size bytes (i:=0) (by omega)
  have l : Bundle.lane x = Envelope.kind s pos := wordAt size bytes (i:=32) (by omega)
  have n : Bundle.nonce x = nonce := (wordAt size bytes (i:=352) (by omega)).trans signed
  have z : Bundle.proofSize x = cdw s (pos+384) := wordAt size bytes (i:=384) (by omega)
  have split : Bundle.Split x nonce :=
    ⟨by rw [r]; exact row,by rw [l]; exact lane,by rw [z]; exact bound,by rw [z]; exact proof,n⟩
  obtain ⟨coverage,evidence⟩ := evidenceBytes (x:=x) (s:=s) size bytes split.fits
  refine ⟨split,addr,bytes,_,pin,coverage,evidence,_,_,_,_,invoked,u,gas,same,?_⟩
  rw [Bundle.evidence,List.length_drop,r,l,z]
  exact p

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
  exact fun x hx => counted fork small ptr span replies.nonceBound (all x hx)

end Blanc.Lift.FlatTransactionGuard.Hook
