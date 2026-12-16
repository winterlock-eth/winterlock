import FlatV.RecoverEntryRelease
import FlatV.ResetAccept

/-! The acceptance check of `reset`, forward (entry 124 from t_086d_c124 to t_0881_c124):
`acceptance.deadline`, `resetDigest(signer, next, true, acceptance.deadline)`, the proof slice and
`_verify(_root(next), digest, 0, acceptance.proof)` for a successor in the built-in leanSPHINCS-f. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- From the successor's root key in memory to the acceptance verifier's answer. The state `b`
is the one the release check left. -/
theorem accept {K E x f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : ResetShape s) (gh : GenesisHashes s b)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ cdw s 4 / 2^64 = 0))
    (root : Reset.RootAt M K s) (lo0 : 128 ≤ K) (hK : K + 192 ≤ f)
    (gate : Gate s b (cdw s 100)) (code1 : builtinCode (cdw s 100) = 1)
    (len : Reset.lenAt s (Reset.acceptPos s) = Nat.toB256 4660)
    (hash : extHash b lsfVerifier = Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b lsfVerifier (lsfInput s (cdw s 132)
      (Reset.resetHash s b 1 (Reset.acceptDeadline s)) (Reset.ptrAt s (Reset.acceptPos s))))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 30000 ≤ L) (hf : f + 40000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.getStor = b.getStor → (∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z) →
      After L M m → Keeps M m f → f ≤ (mword m 64).toNat →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3300000 →
      Reaches prog s (St a (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
        Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_0881_c124 P) :
    Reaches prog s (St b (Nat.toB256 K :: Nat.toB256 2177 :: Nat.toB256 E :: Nat.toB256 x ::
      Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_086d_c124 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hs := shape.signer
  have ast := shape.acceptStruct
  have apo := shape.acceptProof
  have ape := shape.acceptEnd
  have adl := shape.acceptDeadline
  have aof := shape.acceptOffset
  have ap : Reset.acceptPos s < 2^64 := by omega
  have dlw : Reset.acceptDeadline s < 2^64 := by
    unfold Reset.acceptDeadline Reset.deadlineAt
    rw [Nat.mod_eq_of_lt (show Reset.acceptPos s < 2^256 by omega)]
    exact adl
  have cL1 := calc_mono (show L - 2048 ≤ L by omega)
  unfold t_086d_c124
  fpay 49
  swalk 11
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Reset.acceptPos s) ap adl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, _⟩ := deadlineArg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b.state := St.state_inj eq2
  subst hx2
  clear eq2
  change Reaches prog s (St b2 (Nat.toB256 (Reset.acceptDeadline s) :: _) _ _) _ _
  try unfold t_02ef_c124
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 97) (g := t_0cf7_c97) rfl
    (digest (role := 1) (L := L - 2048) fork shape (gh.state sb2)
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
  have root3 := root.keep lo0 (fun i a h => keep3 i a (by omega))
  have kid : mword m3 K = Nat.toB256 (cdw s 100) := root3.id
  have kmat : mword m3 (K + 32) = Nat.toB256 (cdw s 132) := root3.material
  have khgt : mword m3 (K + 128) = Nat.toB256 0 := root3.height
  have wf := af3.wf
  have fp := fp3
  have al := af3.al
  have hM3 := af3.cap
  have gr3 := af3.grow
  have hM : m3.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_0514_c124
  fpay 39
  swalk 8
  try onorm
  refine Reaches.callRet (j := 121) (g := t_440a_c121) rfl
    (slice_fwd (a := Reset.acceptPos s) (by omega) dsz apo ape fork (by slen) (by omega)) LeafS.ret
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
  change Reaches prog s (St b4 (Reset.lenAt s (Reset.acceptPos s) :: Reset.ptrAt s (Reset.acceptPos s) :: _)
    _ _) _ _
  rw [len]
  try unfold t_0522_c124
  fpay 22
  swalk 2
  have sb43 : b4.state = b.state := sb4.trans sb3
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (verify_fwd (id := cdw s 100) (kN := cdw s 132) (L := L) fork
      lo0 (by omega) kid kmat khgt (gate_of_state gate sb43) code1
      ((extHash_state sb43 _).trans hash) (ok.same sb43) (cdw_lt s 100) hLb wf fp al hL hM
      (by omega) fin3 (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨_, a5, mm, gg, fe5, st5, code5, eq5, room5, flo5, keep5⟩ :=
    verifyAtRun (n := 0) fork lo0 (by omega)
      ⟨wf, fp, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb5 : b5.state = a5.state := St.state_inj eq5
  have hm5 := St.memory_inj eq5
  rw [← hm5] at keep5 room5
  have fp5 : (mword m5 64).toNat = fe5 := by
    rw [show mword m5 64 = Nat.toB256 fe5 from room5.free, toNat_toB256', Nat.mod_eq_of_lt (by have := room5.high; omega)]
  clear eq5
  try unfold t_0881_c124
  refine k _ _ _ ?_ ?_ (af5.trans (by omega) (Nat.le_refl _))
    (keep3.thenKeep keep5 (by omega)) (by omega) (by have := calc_mono af5.cap; omega)
  · rw [stor_eq_of_state sb5, st5, stor_eq_of_state sb43]
  · intro z hz
    rw [code_eq_of_state sb5, code5 z (by rw [code_eq_of_state sb43]; exact hz), code_eq_of_state sb43]

end Blanc.Lift.FlatSafeOwner.Live.Recover
