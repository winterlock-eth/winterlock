import FlatV.UpdateDelete
import FlatV.UpdateEntryGrant
import FlatV.GenesisHash

/-! The possession proof of `edit`'s installing branch for a reusable key
(`next.height == 0`, entry 87 blocks 1324 to 135e): the copy of `next` (132),
the grant's deadline (88), `editDigest(signer, target, next, true, deadline)`
(80, role 1), `_verify(next, digest, 0, possession)` (122) for a `next` whose
profile is the built-in leanSPHINCS-f, and `Registration.fact(Possession,
next.profile)` (135), up to the jump to join 22. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Flat.Storage (builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Accepts` depends on the storage of no account and on the code of the
accounts that have code: it carries over to a state that keeps both. -/
theorem Accepts.keep {u : Devm} {addr : Adr} {input : Bytes} (ok : Accepts s b addr input)
    (ne : (b.getCode addr).toList ≠ [])
    (code : ∀ z, (b.getCode z).toList ≠ [] → u.getCode z = b.getCode z) : Accepts s u addr input := by
  have c : u.state.getCode addr = b.state.getCode addr := code addr ne
  refine ⟨ok.depth, by rw [c]; exact ok.plain, ok.regular, ?_⟩
  intro msg frame same gas
  rw [c] at frame
  refine ok.answer msg frame ?_ gas
  intro a nonempty
  have h : u.state.getCode a = b.state.getCode a := code a nonempty
  exact (same a (by rwa [h])).trans h

theorem gate_of_stor {u : Devm} {id : Nat} (g : Gate s b id) (h : u.getStor = b.getStor) : Gate s u id := by
  have e : sto u s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (fun a => congrFun h a) s.currentTarget)
  exact ⟨by rw [e]; exact g.admitted, by rw [e]; exact g.unretired⟩

set_option maxRecDepth 8192 in
/-- The possession arm, from block 1324 (the stack holds the placeholder
acceptance 0) to join 22 with the acceptance `fact(Possession, next.profile)`. -/
theorem possession {f fe f2 L x y : Nat} {r : RowData} {E : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : EditShape s) (gh : GenesisHashes s b)
    (fits : Edit.Fits s 68) (zero : keyWord s 68 128 = 0)
    (pgate : Gate s b (cdw s 68)) (pcode : builtinCode (cdw s 68) = 1)
    (plen : cdw s (Edit.sliceWord s 292) = 4660)
    (pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (approval : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 (keyWord s 68 32)).toBytes ++
        ((Nat.toB256 (Edit.editHash s b 1 (Edit.grantDeadline s))).toBytes ++
          s.data.sliceD (Edit.slicePtr s 292).toNat 4660 0)))
    (nzf : Edit.factHash 2 (cdw s 68) ≠ 0)
    (at1 : RowAt M f fe x y r) (lo : 128 ≤ f) (hfe : fe ≤ f2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f2) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 20000 ≤ L) (hf : f2 + 20000 ≤ L) (fin : f2 ≤ M.size)
    (room : S.length ≤ 1)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g f3, a.getStor = b.getStor → (∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z) →
      RowAt m f fe x y r → fe ≤ f3 → mword m 64 = Nat.toB256 f3 → f3 ≤ m.size →
      After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3300000 →
      Reaches prog s (St a (Nat.toB256 (Edit.factHash 2 (cdw s 68)) :: E :: Nat.toB256 x ::
        (args s ++ tag :: S)) m g) t_139d_c22 P) :
    Reaches prog s (St b (Nat.toB256 0 :: E :: Nat.toB256 x :: (args s ++ tag :: S)) M G) t_1324_c87 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hgr := shape.grant
  have dl := shape.deadline
  have hs := shape.signer
  have ht := shape.target
  have pe := shape.possession
  have dh := shape.head
  have hgp : Edit.grantPos s < 2^64 := by omega
  have gpm : Edit.grantPos s % 2^256 = Edit.grantPos s := Nat.mod_eq_of_lt (by omega)
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have cL1 := calc_mono (show L - 6016 ≤ L by omega)
  have cL0 := calc_mono (show L - 18016 ≤ L by omega)
  have cL5 := calc_mono (show L - 512 ≤ L by omega)
  simp only [args, List.cons_append, List.nil_append]
  unfold t_1324_c87
  fpay 47
  cwalk 10
  try onorm
  refine Reaches.third_eq (y := Nat.toB256 s.data.length)
    (by apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega) ?_
  refine Reaches.callRet (j := 132) (g := t_476b_c132) rfl
    (copy (n := s.data.length) (L := L - 18016) fork fits (by omega) dsz (by omega) wf fp al (by omega) (by omega)
      (by omega) (by omega) fin (by slen) (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, hx1, hsz1, fp1, af1, hg1⟩ := r
  cases e1
  subst hx1
  obtain ⟨m1', g1', eq1, -, key⟩ := Edit.copy (n := 20000) fp run
  clear run
  obtain ⟨kat, -, keep1⟩ := key ⟨wf, fp, by omega, by omega⟩
  have hm1 := St.memory_inj eq1
  have hg1' := St.gas_inj eq1
  rw [St.restack eq1]
  subst hm1 hg1'
  clear eq1
  have at1' := at1.keep lo (keeps_mono keep1 hfe)
  have wf1 := af1.wf
  have al1 := af1.al
  have hM1 := af1.cap
  have gr1 := af1.grow
  have hcm1 := calc_mono hM1
  have fin1 : f2 + 192 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_1335_c87
  fpay 52
  fwalk 12
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Edit.grantPos s) hgp dl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, -⟩ := deadlineArg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b.state := St.state_inj eq2
  subst hx2
  clear eq2
  rw [show cdw s (Edit.grantPos s % 2^256) = Edit.grantDeadline s from rfl]
  try unfold t_03a6_c87_1
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 80) (g := t_0fbd_c80) rfl
    (digest (role := 1) (L := L - 6016) fork (by decide) fits hs ht (gh.state sb2)
      (by omega) wf1 fp1 al1 (by omega) (by omega) (by omega) (by omega) fin1
      (by slen) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b3, x3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  obtain ⟨a3, mm3, gg3, fe3, sa3, eq3, room3, flo3, fhi3, keep3⟩ :=
    Edit.edit_digest_bytes (n := 20000) fork hs ht (by decide)
      ⟨wf1, fp1, by omega, by unfold Edit.editDigestSpace; omega⟩ run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have hm3 := St.memory_inj eq3
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans (sa3.trans sb2)
  rw [← hm3] at room3 keep3
  rw [Edit.editHash_state sb2] at hx3
  subst hx3
  clear eq3
  unfold Edit.editDigestSpace at fhi3
  have fp3 : mword m3 64 = Nat.toB256 fe3 := room3.free
  have fin3 : fe3 ≤ m3.size := by
    have h := af3.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have at3 := at1'.keep lo (keeps_mono keep3 (by omega))
  have kat3 := kat.transport keep3 (by omega) (by omega)
  have kid : mword m3 (f2) = Nat.toB256 (cdw s 68) := kat3.id
  have kmat : mword m3 (f2 + 32) = Nat.toB256 (keyWord s 68 32) := kat3.material
  have khgt : mword m3 (f2 + 128) = Nat.toB256 0 := by rw [kat3.depth, zero]
  have wf3 := af3.wf
  have al3 := af3.al
  have hM3 := af3.cap
  have gr3 := af3.grow
  have hcm3 := calc_mono (show m3.size ≤ L by omega)
  have hlen : Edit.sliceLen s 292 = Nat.toB256 4660 := by
    unfold Edit.sliceLen
    rw [Nat.mod_eq_of_lt (by unfold Edit.sliceWord at pe ⊢; omega), plen]
  try unfold t_134a_c87
  fpay 30
  fwalk 5
  rw [hlen]
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (verify_fwd (id := cdw s 68) (kN := keyWord s 68 32) (L := L - 512) fork
      (by omega) (by omega) kid kmat khgt (gate_of_state pgate sb3) pcode
      ((extHash_state sb3 _).trans pinned) (approval.same sb3) (cdw_lt _ _) (by omega) wf3 fp3 al3 (by omega)
      (by omega) (by omega) fin3 (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨_, a5, mm, gg, fe5, st5, code5, eq5, room5, flo5, keep5⟩ :=
    verifyAtRun (n := 0) fork (by omega) (by omega)
      ⟨wf3, fp3, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb5 : b5.state = a5.state := St.state_inj eq5
  have hm5 := St.memory_inj eq5
  rw [← hm5] at room5 keep5
  clear eq5
  have at5 := at3.keep lo (keeps_mono keep5 (by omega))
  have fp5 : mword m5 64 = Nat.toB256 fe5 := room5.free
  have fin5 : fe5 ≤ m5.size := by
    have h := af5.fin
    rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by have := room5.high; omega)] at h
    exact h
  have hM5 := af5.cap
  have gr5 := af5.grow
  have wf5 := af5.wf
  have al5 := af5.al
  have hcm5 := calc_mono hM5
  try unfold t_1352_c87
  fpay 34
  fwalk 6
  rw [dataWord_eq, Nat.mod_eq_of_lt (by decide : 68 < 2^256)]
  onorm
  refine Reaches.callRet (j := 135) (g := t_1a62_c135) rfl
    (fact_fwd (pf := Nat.toB256 (cdw s 68)) (rl := Nat.toB256 2) fork (by decide)
      (by rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt (cdw_lt _ _)]; exact nzf) hLb wf5 fp5 al5 hL (by omega)
      (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret fun D r run => ?_
  obtain ⟨b6, x6, m6, g6, e6, hx6, fp6, af6, keep6, hg6⟩ := r
  cases e6
  subst hx6
  have hfh : Edit.factHash (Nat.toB256 2).toNat (Nat.toB256 (cdw s 68)).toNat = Edit.factHash 2 (cdw s 68) := by
    rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt (cdw_lt _ _), Nat.mod_eq_of_lt (show 2 < 2^256 by decide)]
  rw [hfh]
  have hcm6 := calc_mono af6.cap
  have fin6 : fe5 + 128 ≤ m6.size := by
    have h := af6.fin
    rw [fp6, toNat_toB256', Nat.mod_eq_of_lt (by have := af6.cap; omega)] at h
    exact h
  obtain ⟨m6', g6', -, keep6', eq6⟩ := factRun (n := 0) ⟨wf5, fp5, by omega, by omega⟩ run
  clear run
  have sb6 : b6.state = b5.state := St.state_inj eq6
  clear eq6 keep6'
  have at6 := at5.keep lo (keeps_mono keep6 (by omega))
  try unfold t_135e_c87
  fpay 68
  fwalk 4
  refine Reaches.jump (g := t_139d_c22) rfl ?_
  rw [← hlen]
  have st6 : b6.getStor = b.getStor := by
    rw [stor_eq_of_state (sb6.trans sb5), st5, stor_eq_of_state sb3]
  refine k _ _ _ (fe5 + 128) st6 ?_ at6 (by omega) fp6 fin6
    (af6.trans (by omega) (Nat.le_refl _)) ?_
  · intro z hz
    rw [code_eq_of_state (sb6.trans sb5), code5 z (by rw [code_eq_of_state sb3]; exact hz), code_eq_of_state sb3]
  · omega

end Blanc.Lift.FlatSafeOwner.Live.Update
