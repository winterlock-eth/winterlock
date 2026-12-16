import FlatV.RecoverEntryDigest
import FlatV.LiveVerify
import FlatV.LiveRetireCheck
import FlatV.ResetVerify

/-! The release check of `reset`, forward (join 8 from t_07c8_c8 to t_07ef_c8):
`release.deadline`, `resetDigest(signer, next, false, release.deadline)`, the proof slice and
`_verify(issuer.key, digest, 0, release.proof)` for an issuer key in the built-in leanSPHINCS-f. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The verifier of the built-in leanSPHINCS-f profile. -/
abbrev lsfVerifier : Adr := (Nat.toB256 (builtinProfile 1).dependency).toAdr

/-- The verifier's input for the key material `k`, the digest `d` and the 4,660-byte proof at `p`. -/
abbrev lsfInput (s : Sevm) (k d : Nat) (p : B256) : Bytes :=
  (Nat.toB256 k).toBytes ++ ((Nat.toB256 d).toBytes ++ s.data.sliceD p.toNat 4660 0)

/-- From the plan's era to the release verifier's answer. -/
theorem release {f0 f1 x y E f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : ResetShape s) (gh : GenesisHashes s b)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ cdw s 4 / 2^64 = 0))
    (at1 : RowAt M f0 f1 x y (rowView s b (cdw s 4))) (lo0 : 128 ≤ f0) (le : f1 ≤ f)
    (gate : Gate s b (rowView s b (cdw s 4)).id) (code1 : builtinCode (rowView s b (cdw s 4)).id = 1)
    (height : (rowView s b (cdw s 4)).height = 0)
    (len : Reset.lenAt s (Reset.releasePos s) = Nat.toB256 4660)
    (hash : extHash b lsfVerifier = Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b lsfVerifier (lsfInput s (rowView s b (cdw s 4)).material
      (Reset.resetHash s b 0 (Reset.releaseDeadline s)) (Reset.ptrAt s (Reset.releasePos s))))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 30000 ≤ L) (hf : f + 40000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.getStor = b.getStor → (∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z) →
      After L M m → Keeps M m f → f ≤ (mword m 64).toNat →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3300000 →
      Reaches prog s (St a (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
        Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_07ef_c8 P) :
    Reaches prog s (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
      Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_07c8_c8 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hs := shape.signer
  have rst := shape.releaseStruct
  have rpo := shape.releaseProof
  have rpe := shape.releaseEnd
  have rdl := shape.releaseDeadline
  have rof := shape.releaseOffset
  have rp : Reset.releasePos s < 2^64 := by omega
  have dlw : Reset.releaseDeadline s < 2^64 := by
    unfold Reset.releaseDeadline Reset.deadlineAt
    rw [Nat.mod_eq_of_lt (show Reset.releasePos s < 2^256 by omega)]
    exact rdl
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have cL1 := calc_mono (show L - 2048 ≤ L by omega)
  unfold t_07c8_c8
  fpay 60
  swalk 2
  rd (x)
  rw [at1.ptr]
  swalk 12
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Reset.releasePos s) rp rdl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, _⟩ := deadlineArg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b.state := St.state_inj eq2
  subst hx2
  clear eq2
  change Reaches prog s (St b2 (Nat.toB256 (Reset.releaseDeadline s) :: _) _ _) _ _
  try unfold t_02ef_c8
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 97) (g := t_0cf7_c97) rfl
    (digest (role := 0) (L := L - 2048) fork shape (gh.state sb2)
      (by rw [sto_state sb2]; exact ngh) (by omega) wf fp al (by omega) (by omega) (by omega) lo fin
      (by slen) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b3, x3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  obtain ⟨a3, mm3, gg3, fe3, sa3, eq3, room3, flo3, fhi3, keep3, -, -⟩ :=
    Reset.digest (n := 30000) fork hs dlw (by decide) ⟨wf, fp, lo, by unfold Reset.digestSpace; omega⟩ run
  clear run
  unfold Reset.digestSpace at fhi3
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have hm3 := St.memory_inj eq3
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans (sa3.trans sb2)
  rw [← hm3] at room3 keep3
  rw [Reset.resetHash_state sb2] at hx3
  subst hx3
  clear eq3
  have fp3 : mword m3 64 = Nat.toB256 fe3 := room3.free
  have fin3 : fe3 ≤ m3.size := by
    have h := af3.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by have := af3.cap; omega)] at h
    exact h
  have kid : mword m3 y = Nat.toB256 (rowView s b (cdw s 4)).id := by
    rw [keep3 y (by omega) (by omega), at1.id]
  have kmat : mword m3 (y + 32) = Nat.toB256 (rowView s b (cdw s 4)).material := by
    rw [keep3 (y + 32) (by omega) (by omega), at1.material]
  have khgt : mword m3 (y + 128) = Nat.toB256 0 := by
    rw [keep3 (y + 128) (by omega) (by omega), at1.height, height]
  have wf := af3.wf
  have fp := fp3
  have al := af3.al
  have hM3 := af3.cap
  have gr3 := af3.grow
  have hM : m3.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_07e1_c8
  fpay 39
  swalk 8
  try onorm
  refine Reaches.callRet (j := 121) (g := t_440a_c121) rfl
    (slice_fwd (a := Reset.releasePos s) (by omega) dsz rpo rpe fork (by slen) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b4, X4, g4, e4, hg4⟩ := r
  cases e4
  obtain ⟨g4', eq4⟩ := readSlice run
  clear run
  have hX4 := St.stack_inj eq4
  have sb4 : b4.state = b3.state := St.state_inj eq4
  clear eq4
  rw [hX4]
  clear hX4
  change Reaches prog s (St b4 (Reset.lenAt s (Reset.releasePos s) :: Reset.ptrAt s (Reset.releasePos s) :: _)
    _ _) _ _
  rw [len]
  try unfold t_0522_c8
  fpay 22
  swalk 2
  have sb43 : b4.state = b.state := sb4.trans sb3
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (verify_fwd (id := (rowView s b (cdw s 4)).id) (kN := (rowView s b (cdw s 4)).material) (L := L) fork
      (by omega) (by omega) kid kmat khgt (gate_of_state gate sb43) code1
      ((extHash_state sb43 _).trans hash) (ok.same sb43) (rowView_id_lt s b (cdw s 4)) hLb wf fp al hL hM
      (by omega) fin3 (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨_, a5, mm, gg, fe5, st5, code5, eq5, room5, flo5, keep5⟩ :=
    verifyAtRun (n := 0) fork (by omega) (by omega)
      ⟨wf, fp, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb5 : b5.state = a5.state := St.state_inj eq5
  have hm5 := St.memory_inj eq5
  rw [← hm5] at keep5 room5
  have fp5 : (mword m5 64).toNat = fe5 := by
    rw [show mword m5 64 = Nat.toB256 fe5 from room5.free, toNat_toB256', Nat.mod_eq_of_lt (by have := room5.high; omega)]
  clear eq5
  try unfold t_07ef_c8
  refine k _ _ _ ?_ ?_ (af5.trans (by omega) (Nat.le_refl _))
    (keep3.thenKeep keep5 (by omega)) (by omega) (by have := calc_mono af5.cap; omega)
  · rw [stor_eq_of_state sb5, st5, stor_eq_of_state sb43]
  · intro z hz
    rw [code_eq_of_state sb5, code5 z (by rw [code_eq_of_state sb43]; exact hz), code_eq_of_state sb43]

end Blanc.Lift.FlatSafeOwner.Live.Recover
