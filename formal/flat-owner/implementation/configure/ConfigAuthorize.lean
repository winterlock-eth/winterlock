import FlatV.ConfigGate

/-! `configure` from its first instruction to the verifier call: `_manager(signer)`,
`_current(signed.deadline)`, `p.id()`, the retirement flag, the signer's row, the digest
and the proof slice. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem authorize {survivor enable signer f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (managerSpace + (32768+n))) (hs : signer < 2^128) (he : enable < 2)
    (run : SFunc.Run prog s (St b (Nat.toB256 survivor :: Nat.toB256 (configSigned s) :: Nat.toB256 enable ::
      Nat.toB256 36 :: Nat.toB256 signer :: tag :: S) M G) t_0467_c107 (.returned d)) :
    Manager s b (Nat.toB256 signer) ∧ s.benvStat.time.toNat ≤ configDeadline s ∧ configDeadline s < 2^64 ∧
    cdw s 196 < 2 ∧ cdw s 36 < 2^160 ∧ cdw s 100 < 2^160 ∧
    sto b s.currentTarget (mapSlot (targetId s) 5) / 2^64 % 256 = 0 ∧
    (s.data.length < 2^256 → (configPtr s).toNat + (configLen s).toNat < 2^256) ∧
    ∃ a m g x y f1 f2, a.state = b.state ∧ a.logs = b.logs ∧
      RowAt m f f1 x y (rowView s b signer) ∧ f1 ≤ f2 ∧ Room m f2 n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 5933 :: configLen s :: configPtr s :: Nat.toB256 0 ::
        Nat.toB256 (configDigestWord s b signer (targetId s) enable (configDeadline s)) :: Nat.toB256 y ::
        Nat.toB256 1319 :: Nat.toB256 (targetId s) :: Nat.toB256 survivor :: Nat.toB256 (configSigned s) ::
        Nat.toB256 enable :: Nat.toB256 36 :: Nat.toB256 signer :: tag :: S) m g)
        (SFunc.callNext 122 t_0527_c107) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 119) (by decide) rfl p
  have log0 := cfgSilent (k := 119) (by decide) rfl e
  obtain ⟨mgr,a0,m0,g0,f0,sa0,rfl,r0,l0,u0,k0⟩ := manager_check (n := 32768+n) fork hs
    ⟨room.wf,room.free,room.low,by have := room.high; unfold managerSpace at this; omega⟩ e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,dl⟩ := deadlineArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 168) (by decide) rfl p
  obtain ⟨_,rfl,now⟩ := currentRun e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 117) (by decide) rfl p
  obtain ⟨m1,_,rfl,r1,k1,at1,flag⟩ := copy (n := 32576+n)
    ⟨r0.wf,r0.free,r0.low,by have := r0.high; omega⟩ e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 183) (by decide) rfl p
  obtain ⟨m2,_,rfl,r2,k2⟩ := hash (n := 32320+n)
    ⟨r1.wf,r1.free,r1.low,by have := r1.high; omega⟩ (le_refl _) at1 e
  clear e
  obtain ⟨unretired,a3,m3,g3,sa3,la3,sc3,p⟩ := gate fork r2.wf p
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 100) (by decide) rfl p
  have log4 := cfgSilent (k := 100) (by decide) rfl e
  obtain ⟨a4,m4,_,x,y,f4,sa4,rfl,at4,r4,l4,u4,k4⟩ := rowLookup (n := 24128+n) fork
    (sc3.room ⟨r2.wf,r2.free,r2.low,by have := r2.high; omega⟩) hs e
  clear e
  have pt := at4.ptr
  unfold mword at pt
  have h4 := r4.high
  have wf4 := r4.wf
  have fp4 := r4.free
  have lo4 := r4.low
  have xl := at4.lo
  have xh := at4.hi
  ow at p
  mnorm [pt] at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,_⟩ := deadlineArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 85) (by decide) rfl p
  have log5 := cfgSilent (k := 85) (by decide) rfl e
  obtain ⟨a5,m5,_,f5,sa5,rfl,r5,l5,u5,k5⟩ := digest (n := 7744+n) fork
    ⟨by mem_disch,by mem_simp; exact fp4,lo4,by omega⟩ hs he e
  clear e
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 121) (by decide) rfl p
  have span : s.data.length < 2^256 → (configPtr s).toNat + (configLen s).toNat < 2^256 :=
    fun data => readSlice_span data e
  obtain ⟨_,rfl⟩ := readSlice e
  clear e
  ow at p
  have s3 : a3.state = b.state := sa3.trans sa0
  rw [configDigestWord_state (sa4.trans s3)] at p
  rw [rowView_state s3] at at4
  rw [sto_state sa0] at unretired
  rw [Nat.mod_eq_of_lt dl] at now
  have k6 : Keeps m4 (m4.extend x 32) f4 := by
    intro i a h
    unfold mword
    mem_simp
  refine ⟨mgr,now,dl,flag,at1.adapterBound,at1.dependencyBound,unretired,span,
    a5,m5,_,x,y,f4,f5,sa5.trans (sa4.trans s3),?_,
    (at4.keep (by omega) (k6.thenKeep k5 (le_refl _))).lower (by omega),l5,
    ⟨r5.wf,r5.free,r5.low,by have := r5.high; omega⟩,p⟩
  exact log5.trans (log4.trans (la3.trans log0))

end Blanc.Lift.FlatSafeOwner.Config
