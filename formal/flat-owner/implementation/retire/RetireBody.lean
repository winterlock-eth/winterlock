import FlatV.RetireStores

/-! `retireGroup` between the issuer's manager check and the verifier call: the deadline
(`_current`), the different-group check, the signing row's key, the deadline again, the
retirement digest and the proof slice. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem retireDigestWord_state {a : Devm} {signer group deadline : Nat} (h : a.state = b.state) :
    retireDigestWord s a signer group deadline = retireDigestWord s b signer group deadline := by
  unfold retireDigestWord retireBody
  rw [planWord_state h, rowView_state h, sto_state h, genesisMaterial_state h]

theorem beforeVerify {survivor group signer f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (24576+n)) (hs : signer < 2^128) (hg : group < 2^64)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0d50_c93 (.done (.returned d))) :
    s.benvStat.time.toNat ≤ deadlineOf s ∧ deadlineOf s < 2^64 ∧ signer / 2^64 ≠ group ∧
    (s.data.length < 2^256 → (proofPtr s).toNat + (proofLen s).toNat < 2^256) ∧
    ∃ a m g x y f1 f2, a.state = b.state ∧ a.logs = b.logs ∧
      RowAt m f f1 x y (rowView s b signer) ∧ f1 ≤ f2 ∧ Room m f2 n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 5933 :: proofLen s :: proofPtr s :: Nat.toB256 0 ::
        Nat.toB256 (retireDigestWord s b signer group (deadlineOf s)) :: Nat.toB256 y :: Nat.toB256 3576 ::
        Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group :: Nat.toB256 signer :: tag :: S) m g)
        (SFunc.callNext 122 t_0df8_c93) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := p0
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,dl⟩ := deadline e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 168) (by decide) rfl p
  obtain ⟨_,rfl,now⟩ := currentRun e
  clear e
  ow at p
  obr p with sep
  onorm at sep
  have differ : signer / 2^64 ≠ group := by
    have e1 : signer % 2^128 % 2^256 = signer := by omega
    have e2 : signer / 2^64 % 2^128 % 2^256 = signer / 2^64 := by omega
    have e3 : group % 2^64 % 2^256 = group := by omega
    simp only [Nat.reducePow] at e1 e2 e3
    simp only [mask128, mask64, Nat.reducePow] at sep
    rw [e1, e2, e3] at sep
    intro h
    simp only [Nat.reducePow] at h
    rw [h, Nat.add_sub_cancel, Nat.mod_self] at sep
    exact sep rfl
  clear sep
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 100) (by decide) rfl p
  obtain ⟨a1,m1,_,x,y,f1,sa1,rfl,at1,r1,l1,u1,k1⟩ := rowLookup (n := 16384+n) fork ⟨wf,fp,lo,by omega⟩ hs e
  have log1 := silentCall (k := 100) (by decide) rfl e
  clear e
  have pt := at1.ptr
  unfold mword at pt
  have h2 := r1.high
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  have xl := at1.lo
  have xh := at1.hi
  ow at p
  mnorm [pt] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,_⟩ := deadline e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 105) (by decide) rfl p
  have log2 := silentCall (k := 105) (by decide) rfl e
  obtain ⟨a2,m2,_,f2,sa2,rfl,r2,l2,u2,k2⟩ := digest_bytes (n := n) fork
    ⟨by mem_disch,by mem_simp; exact fp1,lo1,by omega⟩ hs hg e
  clear e
  have wf2 := r2.wf
  have fp2 := r2.free
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := enter (k := 121) (by decide) rfl p
  have span : (s.data.length < 2^256 → (proofPtr s).toNat + (proofLen s).toNat < 2^256) := fun data => proofSlice_span data e
  obtain ⟨_,rfl⟩ := proofSlice e
  clear e
  ow at p
  rw [retireDigestWord_state sa1] at p
  have k0 : Keeps m1 (m1.extend x 32) f1 := by
    intro i a h
    unfold mword
    mem_simp
  rw [Nat.mod_eq_of_lt dl] at now
  refine ⟨now,dl,differ,span,a2,m2,_,x,y,f1,f2,sa2.trans sa1,?_,
    at1.keep lo (k0.thenKeep k2 (le_refl _)),l2,r2,p⟩
  exact log2.trans log1

end Blanc.Lift.FlatSafeOwner
