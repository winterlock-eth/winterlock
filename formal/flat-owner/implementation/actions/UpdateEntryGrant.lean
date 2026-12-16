import FlatV.UpdateOpening
import FlatV.UpdateEntryDigest

/-! `edit`'s body from the return of `_allowed` to the branch on
`next.profile` (entry 87, blocks 10c9 to 10f1): the grant's deadline (88),
`editDigest(signer, target, next, false, deadline)` (80), the grant's proof
slice (121) and `_verify(issuer.key, digest, 0, grant.proof)` (122) for an
issuer whose key is the built-in leanSPHINCS-f at height 0. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem keeps_mono {a c : Mem} {f g : Nat} (h : Keeps a c g) (le : f ≤ g) : Keeps a c f :=
  fun i lo hi => h i lo (by omega)

set_option maxRecDepth 8192 in
/-- The grant's proof is read and verified. The issuer's row stays in memory. -/
theorem grant {f fe f2 L x y : Nat} {E : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : EditShape s) (gh : GenesisHashes s b)
    (fits : Edit.Fits s 68)
    (gate : Gate s b (Edit.lookup s b 4).id) (code1 : builtinCode (Edit.lookup s b 4).id = 1)
    (height : (Edit.lookup s b 4).height = 0)
    (len : cdw s (Edit.grantAt s) = 4660)
    (pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (approval : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 (Edit.lookup s b 4).material).toBytes ++
        ((Nat.toB256 (Edit.editHash s b 0 (Edit.grantDeadline s))).toBytes ++
          s.data.sliceD (Edit.grantPtr s).toNat 4660 0)))
    (at1 : RowAt M f fe x y (Edit.lookup s b 4)) (lo : 128 ≤ f) (hfe : fe ≤ f2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f2) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 20000 ≤ L) (hf : f2 + 20000 ≤ L) (fin : f2 ≤ M.size)
    (room : S.length ≤ 1)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g f3, a.getStor = b.getStor → (∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) →
      RowAt m f fe x y (Edit.lookup s b 4) → fe ≤ f3 → mword m 64 = Nat.toB256 f3 → f3 ≤ m.size →
      After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3300000 →
      Reaches prog s (St a (E :: Nat.toB256 x :: (args s ++ tag :: S)) m g) t_10f1_c87 P) :
    Reaches prog s (St b (E :: Nat.toB256 x :: (args s ++ tag :: S)) M G) t_10c9_c87 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hgr := shape.grant
  have dl := shape.deadline
  have dpo := shape.proofOffset
  have dpe := shape.proofEnd
  have hs := shape.signer
  have ht := shape.target
  have hgp : Edit.grantPos s < 2^64 := by omega
  have gp32 : (Edit.grantPos s + 32) % 2^256 = Edit.grantPos s + 32 := Nat.mod_eq_of_lt (by omega)
  have gpm : Edit.grantPos s % 2^256 = Edit.grantPos s := Nat.mod_eq_of_lt (by omega)
  have gat : Edit.grantAt s = Edit.grantPos s + cdw s (Edit.grantPos s + 32) := by
    unfold Edit.grantAt
    rw [gp32]
  have hlen : Edit.grantLen s = Nat.toB256 4660 := by
    unfold Edit.grantLen
    rw [Nat.mod_eq_of_lt (by omega), len]
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have cL1 := calc_mono (show L - 6016 ≤ L by omega)
  simp only [args, List.cons_append, List.nil_append]
  unfold t_10c9_c87
  fpay 63
  swalk 2
  rd (x)
  rw [at1.ptr]
  swalk 13
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Edit.grantPos s) hgp dl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := deadlineArg run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  clear eq1
  rw [show cdw s (Edit.grantPos s % 2^256) = Edit.grantDeadline s from rfl]
  try unfold t_03a6_c87
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 80) (g := t_0fbd_c80) rfl
    (digest (role := 0) (L := L - 6016) fork (by decide) fits hs ht (gh.state sb1)
      (by omega) wf fp al (by omega) (by omega) (by omega) (by omega) fin
      (by slen) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨a2, mm2, gg2, fe2, sa2, eq2, room2, flo2, fhi2, keep2⟩ :=
    Edit.edit_digest_bytes (n := 20000) fork hs ht (by decide)
      ⟨wf, fp, by omega, by unfold Edit.editDigestSpace; omega⟩ run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have hm2 := St.memory_inj eq2
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans (sa2.trans sb1)
  rw [← hm2] at room2 keep2
  rw [Edit.editHash_state sb1] at hx2
  subst hx2
  clear eq2
  unfold Edit.editDigestSpace at fhi2
  have fp2 : mword m2 64 = Nat.toB256 fe2 := room2.free
  have fin2 : fe2 ≤ m2.size := by
    have h := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have keep2' := keeps_mono keep2 hfe
  have at2 := at1.keep lo keep2'
  have kid : mword m2 y = Nat.toB256 (Edit.lookup s b 4).id := at2.id
  have kmat : mword m2 (y + 32) = Nat.toB256 (Edit.lookup s b 4).material := at2.material
  have khgt : mword m2 (y + 128) = Nat.toB256 0 := by rw [at2.height, height]
  have wf2 := af2.wf
  have al2 := af2.al
  have hM2 := af2.cap
  have gr2 := af2.grow
  have hcm2 := calc_mono (show m2.size ≤ L by omega)
  try unfold t_10e3_c87
  fpay 39
  swalk 8
  try onorm
  refine Reaches.callRet (j := 121) (g := t_440a_c121) rfl
    (slice_fwd (a := Edit.grantPos s) (by omega) dsz (by omega) (by omega) fork (by slen) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b3, X3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨g3', eq3⟩ := readSlice run
  clear run
  have hX3 := St.stack_inj eq3
  have sb3 : b3.state = b2.state := St.state_inj eq3
  clear eq3
  have hlen' : Nat.toB256 (cdw s ((Edit.grantPos s + cdw s ((Edit.grantPos s + 32) % 2^256)) % 2^256)) =
      Nat.toB256 4660 := by
    rw [gp32, ← gat, Nat.mod_eq_of_lt (show Edit.grantAt s < 2^256 by omega), len]
  have hptr : Nat.toB256 (Edit.grantPos s + cdw s ((Edit.grantPos s + 32) % 2^256) + 32) = Edit.grantPtr s := by
    unfold Edit.grantPtr
    rw [gat, gp32]
  rw [hX3, hlen', hptr]
  clear hX3
  try unfold t_0522_c87
  fpay 22
  swalk 2
  have sb32 : b3.state = b.state := sb3.trans sb2
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (verify_fwd (id := (Edit.lookup s b 4).id) (kN := (Edit.lookup s b 4).material) (L := L) fork
      (by omega) (by omega) kid kmat khgt (gate_of_state gate sb32) code1
      ((extHash_state sb32 _).trans pinned) (approval.same sb32) (rowView_id_lt s b _) hLb wf2 fp2 al2 hL
      (by omega) (by omega) fin2 (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨_, a5, mm, gg, fe5, st5, code5, eq5, room5, flo5, keep5⟩ :=
    verifyAtRun (n := 0) fork (by omega) (by omega)
      ⟨wf2, fp2, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb5 : b5.state = a5.state := St.state_inj eq5
  have hm5 := St.memory_inj eq5
  rw [← hm5] at room5 keep5
  clear eq5
  have at5 := at2.keep lo (keeps_mono keep5 (by omega))
  have fp5 : mword m5 64 = Nat.toB256 fe5 := room5.free
  have fin5 : fe5 ≤ m5.size := by
    have h := af5.fin
    rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by have := room5.high; omega)] at h
    exact h
  have hM5 := af5.cap
  refine k _ _ _ fe5 ?_ ?_ at5 (by omega) fp5 fin5 (af5.trans (by omega) (Nat.le_refl _))
    (by have := calc_mono af5.cap; omega)
  · rw [stor_eq_of_state sb5, st5, stor_eq_of_state sb32]
  · intro x hx
    rw [code_eq_of_state sb5, code5 x (by rw [code_eq_of_state sb32]; exact hx), code_eq_of_state sb32]

end Blanc.Lift.FlatSafeOwner.Live.Update
