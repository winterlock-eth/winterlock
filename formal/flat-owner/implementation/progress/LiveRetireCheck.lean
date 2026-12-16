import FlatV.LiveVerify
import FlatV.LiveManager
import FlatV.LiveDigest
import FlatV.RetireBody

/-! `retireGroup`'s body up to the verifier's answer, forward: the issuer is a
manager (119), the block time is not after the signed deadline (88, 168), the
signer's group differs from the retired group, the signer's row is read (100),
the retirement digest is built (105), the proof slice is read (121) and
`_verify` (122) accepts for the built-in leanSPHINCS-f key. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem stor_eq_of_state {a : Devm} (h : a.state = b.state) : a.getStor = b.getStor := by
  funext x
  unfold Devm.getStor Devm.getAcct
  rw [h]

theorem code_eq_of_state {a : Devm} (h : a.state = b.state) (x : Adr) : a.getCode x = b.getCode x := by
  unfold Devm.getCode Devm.getAcct
  rw [h]

theorem gate_of_state {a : Devm} {id : Nat} (g : Gate s b id) (h : a.state = b.state) : Gate s a id :=
  ⟨by rw [sto_state h]; exact g.admitted, by rw [sto_state h]; exact g.unretired⟩

/-- From the issuer's manager check to the group test: `_manager(signer)`,
the deadline and `_current`, and `signer >> 64 != group`. -/
theorem retireCheck_fwd {survivor group signer f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hs : signer < 2^128) (hg : group < 2^64)
    (gh : GenesisHashes s b) (mgr : Manager s b (Nat.toB256 signer))
    (hp : signedPos s < 2^64) (dlw : deadlineOf s < 2^64) (now : s.benvStat.time.toNat ≤ deadlineOf s)
    (differ : signer / 2^64 ≠ group)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 768 ≤ L) (hf : f + 4224 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.state = b.state → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 72000 →
      Reaches prog s (St a (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
        Nat.toB256 signer :: tag :: S) m g) t_0dcb_c93 P) :
    Reaches prog s (St b (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0d47_c93 P := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dl' : cdw s (signedPos s) < 2^64 := by
    unfold deadlineOf at dlw
    rwa [Nat.mod_eq_of_lt (by omega)] at dlw
  unfold t_0d47_c93
  fpay 28
  swalk 4
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd fork hs gh mgr hLb wf fp al hL hM hf lo sz (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨_, a1, m1', g1', fe1, sa1, eq1, -, -, -, -⟩ := manager_check (n := 0) fork hs ⟨wf, fp, lo, by omega⟩ run
  clear run
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1
  have cm1 := calc_mono af1.cap
  try unfold t_0d50_c93
  fpay 40
  swalk 8
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := signedPos s) hp dl' fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, _⟩ := deadline run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b1.state := St.state_inj eq2
  subst hx2
  clear eq2
  try unfold t_0480_c93
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 168) (g := t_16b2_c168) rfl
    (current_fwd (t := deadlineOf s) fork (by rwa [Nat.mod_eq_of_lt dlw]) (by slen) (by omega)) Leaf0.ret
    fun D r run => ?_
  obtain ⟨b3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨g3', eq3, _⟩ := currentRun run
  clear run
  have sb3 : b3.state = b2.state := St.state_inj eq3
  clear eq3
  try unfold t_0d60_c93
  fpay 60
  swalk 14
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    onorm at h
    simp only [mask128, mask64, Nat.reducePow] at h
    have e1 : signer % 2^128 % 2^256 = signer := by omega
    have e2 : signer / 2^64 % 2^128 % 2^256 = signer / 2^64 := by omega
    have e3 : group % 2^64 % 2^256 = group := by omega
    simp only [Nat.reducePow] at e1 e2 e3
    rw [e1, e2, e3] at h
    omega
  · try unfold t_0dcb_c93
    exact k _ _ _ (sb3.trans (sb2.trans sb1)) af1 (by omega)

/-- From the signer's row to the verifier's answer: `rowAt(signer)`, the
deadline, `retireDigest`, the proof slice and `_verify` for the built-in key. -/
theorem retireVerify_fwd {survivor group signer f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : RetireShape s) (hs : signer < 2^128) (hg : group < 2^64)
    (gh : GenesisHashes s b) (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ group = 0))
    (len : cdw s (slicePos s) = 4660)
    (gate : Gate s b (rowView s b signer).id) (code1 : builtinCode (rowView s b signer).id = 1)
    (height : (rowView s b signer).height = 0)
    (hash : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 (rowView s b signer).material).toBytes ++
        ((Nat.toB256 (retireDigestWord s b signer group (deadlineOf s))).toBytes ++
          s.data.sliceD (proofPtr s).toNat 4660 0)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 30000 ≤ L) (hf : f + 40000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.getStor = b.getStor → (∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) →
      After L M m → G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3300000 →
      Reaches prog s (St a (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
        Nat.toB256 signer :: tag :: S) m g) t_0df8_c93 P) :
    Reaches prog s (St b (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0dcb_c93 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have dst := shape.struct
  have dpo := shape.proofOffset
  have dpe := shape.proofEnd
  have hp : signedPos s < 2^64 := by omega
  have dl' : cdw s (signedPos s) < 2^64 := shape.deadline
  have sp32 : (signedPos s + 32) % 2^256 = signedPos s + 32 := Nat.mod_eq_of_lt (by omega)
  have slp : slicePos s = signedPos s + cdw s (signedPos s + 32) := by unfold slicePos; rw [sp32]
  have fits : signedPos s + cdw s (signedPos s + 32) + 32 + cdw s (signedPos s + cdw s (signedPos s + 32)) ≤
      s.data.length := by rw [← slp]; omega
  have hlen : proofLen s = Nat.toB256 4660 := by
    unfold proofLen
    rw [Nat.mod_eq_of_lt (by omega), len]
  have cL1 := calc_mono (show L - 8192 ≤ L by omega)
  have cL2 := calc_mono (show L - 2048 ≤ L by omega)
  unfold t_0dcb_c93
  fpay 31
  swalk 5
  -- rowAt(signer)
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 8192) fork (by omega) hs gh wf fp al (by omega) (by omega) (by omega) lo (by slen)
      (by omega) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨a1, mm1, gg1, x, y, fe, sa1, eq1, at1, room1, flo, fhi, keep1⟩ :=
    rowLookup (n := 30000) fork ⟨wf, fp, lo, by omega⟩ hs run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  subst hx1
  rw [← hm1] at at1 room1 keep1
  clear eq1
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have fp1 : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM1 := af1.cap
  have gr1 := af1.grow
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_0dd7_c93
  fpay 49
  swalk 1
  rd (x)
  rw [at1.ptr]
  swalk 9
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := signedPos s) hp dl' fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, dlw⟩ := deadline run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b1.state := St.state_inj eq2
  subst hx2
  clear eq2
  try unfold t_0294_c93
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 105) (g := t_0a28_c105) rfl
    (retireDigest_fwd (L := L - 2048) fork hg hs (gh.state (sb2.trans sb1))
      (by rw [sto_state (sb2.trans sb1)]; exact ngh) (by omega) wf fp al (by omega) (by omega) (by omega)
      (by omega) fin1 (by slen) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b3, x3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  obtain ⟨a3, mm3, gg3, fe3, sa3, eq3, room3, flo3, fhi3, keep3⟩ :=
    digest_bytes (n := 30000) fork ⟨wf, fp, by omega, by omega⟩ hs hg run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have hm3 := St.memory_inj eq3
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans (sa3.trans (sb2.trans sb1))
  rw [← hm3] at room3 keep3
  rw [retireDigestWord_state (sb2.trans sb1)] at hx3
  subst hx3
  clear eq3
  have fp3 : mword m3 64 = Nat.toB256 fe3 := room3.free
  have fin3 : fe3 ≤ m3.size := by
    have h := af3.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  -- the key's words survive the digest's allocations
  have kid : mword m3 y = Nat.toB256 (rowView s b signer).id := by
    rw [keep3 y (by omega) (by omega), at1.id]
  have kmat : mword m3 (y + 32) = Nat.toB256 (rowView s b signer).material := by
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
  try unfold t_0dea_c93
  fpay 39
  swalk 8
  try onorm
  refine Reaches.callRet (j := 121) (g := t_440a_c121) rfl
    (slice_fwd (a := signedPos s) (by omega) dsz (by omega) fits fork (by slen) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b4, X4, g4, e4, hg4⟩ := r
  cases e4
  obtain ⟨g4', eq4⟩ := proofSlice run
  clear run
  have hX4 := St.stack_inj eq4
  have sb4 : b4.state = b3.state := St.state_inj eq4
  clear eq4
  rw [hX4, hlen]
  clear hX4
  try unfold t_0522_c93
  fpay 22
  swalk 2
  have sb43 : b4.state = b.state := sb4.trans sb3
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (verify_fwd (id := (rowView s b signer).id) (kN := (rowView s b signer).material) (L := L) fork
      (by omega) (by omega) kid kmat khgt (gate_of_state gate sb43) code1
      ((extHash_state sb43 _).trans hash) (ok.same sb43) (rowView_id_lt s b signer) hLb wf fp al hL hM
      (by omega) fin3 (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨_, a5, mm, gg, fe5, st5, code5, eq5, -, -, -⟩ :=
    verifyAtRun (n := 0) fork (by omega) (by omega)
      ⟨wf, fp, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb5 : b5.state = a5.state := St.state_inj eq5
  clear eq5
  try unfold t_0df8_c93
  refine k _ _ _ ?_ ?_ (af5.trans (by omega) (Nat.le_refl _)) (by have := calc_mono af5.cap; omega)
  · rw [stor_eq_of_state sb5, st5, stor_eq_of_state sb43]
  · intro x hx
    rw [code_eq_of_state sb5, code5 x (by rw [code_eq_of_state sb43]; exact hx), code_eq_of_state sb43]

end Blanc.Lift.FlatSafeOwner.Live
