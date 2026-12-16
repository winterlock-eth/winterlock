import FlatV.CatalogEnable
import FlatV.LiveRetire
import FlatV.ConfigProof

/-! A `configure` call with valid inputs and enough gas succeeds, for an issuer
whose signature method supplies the walk of `_verify` (`VerifyWalk`): the
built-in leanSPHINCS-f (`ApprovalLsf.walk`, code 1, index 0, height 0, a 4,660-byte
proof) and the built-in original leanSPHINCS (`VerifyWalk.original`, code 2, a
5,684-byte proof). Both branches are covered: retiring the target, and enabling a
target that is not yet admitted in this era and whose profile is present. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Storage words `configure` does not write for the target `id`: its status
word and the six profile words `_keep` may store. -/
def Kept (id i : Nat) : Prop :=
  i % 2^256 ≠ mapSlot id 5 % 2^256 ∧ ∀ j, j < 6 → i % 2^256 ≠ (mapSlot id 4 + j) % 2^256

theorem wrRetire_kept {id i : Nat} {w : Nat → Nat} (h : Kept id i) : Config.wrRetire id w i = w i := by
  unfold Config.wrRetire
  rw [ite_eq_right h.1]

theorem wrEnable_kept {q : Profile} {id i : Nat} {w : Nat → Nat} (h : Kept id i) :
    Config.wrEnable q id w i = w i := by
  obtain ⟨h5, h4⟩ := h
  have a0 := h4 0 (by decide)
  have a1 := h4 1 (by decide)
  have a2 := h4 2 (by decide)
  have a3 := h4 3 (by decide)
  have a4 := h4 4 (by decide)
  have a5 := h4 5 (by decide)
  rw [Nat.add_zero] at a0
  unfold Config.wrEnable
  simp only [ite_eq_right h5]
  unfold Config.keep
  split
  · unfold Config.wrProfile
    simp only [ite_eq_right a0, ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_right a4, ite_eq_right a5]
  · rfl

/-- The inputs of a successful `configure` call. The issuer's signature method
supplies the walk of `_verify` on the signed digest (`approval`). The
signed deadline is an input condition (`deadline`). `sep` names what makes the
survivor a manager after the call: the words its check reads are not among
the words the call writes, so a survivor that relies on the newly enabled or
retired profile is not covered. -/
structure Ready (s : Sevm) (b : Devm) : Prop where
  write : s.isStatic = false
  shape : ConfigShape s
  deadline : s.benvStat.time.toNat ≤ Config.configDeadline s
  issuer : Manager s b (Nat.toB256 (cdw s 4))
  survivor : Manager s b (Nat.toB256 (cdw s 292))
  sep : ManagerReads s b (cdw s 292) (Kept (Config.targetId s))
  genesis : GenesisHashes s b
  unretired : sto b s.currentTarget (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0
  approval : VerifyWalk s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
    (rowView s b (cdw s 4)).height (signedDigest s b) 0 (Config.configPtr s) (Config.configLen s)
  fresh : cdw s 228 ≠ 0 → ¬ admittedFlag (sto b s.currentTarget) (Config.targetId s)
  present : cdw s 228 ≠ 0 → PresentFor b (Config.targetId s) (Config.proposed s)
  dependency : cdw s 228 ≠ 0 → builtinCode (Config.targetId s) ≠ 0 →
    (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ []

/-- An approval by an issuer whose key is the built-in leanSPHINCS-f at height 0: a
4,660-byte proof the pinned verifier (with code) accepts on the signed digest. -/
structure ApprovalLsf (s : Sevm) (b : Devm) : Prop where
  gate : Gate s b (rowView s b (cdw s 4)).id
  builtin : builtinCode (rowView s b (cdw s 4)).id = 1
  height : (rowView s b (cdw s 4)).height = 0
  length : cdw s (Config.configSigned s + cdw s (Config.configSigned s + 32)) = 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  pinnedCode : (b.getCode (Nat.toB256 (builtinProfile 1).dependency).toAdr).toList ≠ []
  approval : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (rowView s b (cdw s 4)).material).toBytes ++
      ((Nat.toB256 (signedDigest s b)).toBytes ++ s.data.sliceD (Config.configPtr s).toNat 4660 0))

/-- Built-in code 1 supplies the approval's walk. -/
theorem ApprovalLsf.walk (fork : CoveredFork s.benvStat.fork) (shape : ConfigShape s) (a : ApprovalLsf s b) :
    VerifyWalk s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
      (rowView s b (cdw s 4)).height (signedDigest s b) 0 (Config.configPtr s) (Config.configLen s) := by
  have dsz := shape.size
  have dst := shape.struct
  have dpo := shape.proofOffset
  have sp32 : (Config.configSigned s + 32) % 2^256 = Config.configSigned s + 32 := Nat.mod_eq_of_lt (by omega)
  have hlen : Config.configLen s = Nat.toB256 4660 := by
    unfold Config.configLen
    rw [sp32, Nat.mod_eq_of_lt (by omega), a.length]
  rw [hlen, a.height]
  exact VerifyWalk.lsf fork a.gate a.builtin (rowView_id_lt s b _) a.pinned a.pinnedCode a.approval

/-- `configure`'s body (entry 107) from the entry memory. -/
theorem body {b0 : Devm} (ready : Ready s b) (sb : b0.state = b.state)
    (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (sz : 96 ≤ M.size)
    (hMs : M.size ≤ 128) (room : S.length ≤ 2) (gas : 3750000 ≤ G) :
    Reaches prog s (St b0 (bodyStack s tag S) M G) t_0467_c107 (Ret0 81920 3750000 M S G) := by
  have sh := ready.shape
  have hs := sh.signer
  have hv := sh.survivor
  have he := sh.enable
  have hcm := calc_mono hMs
  have k1 : calculateMemoryGasCost 8192 ≤ 1000 := by decide
  have k2 : calculateMemoryGasCost 66560 ≤ 14700 := by decide
  have k3 : calculateMemoryGasCost 66944 ≤ 14830 := by decide
  have k4 : calculateMemoryGasCost 76160 ≤ 18203 := by decide
  have k6 : calculateMemoryGasCost 66752 ≤ 14760 := by decide
  refine begin (L := 8192) fork sh (ready.genesis.state sb) ((Manager.state sb _).mpr ready.issuer)
    ready.deadline (by rw [sto_state sb]; exact ready.unretired) (by decide) wf fp al (by decide) (by omega)
    (by omega) (by decide) sz (by slen) (by omega) ?_
  intro a1 m1 g1 sa1 af1 hg1
  have s1 : a1.state = b.state := sa1.trans sb
  obtain ⟨f1, hf1⟩ : ∃ f1, (mword m1 64).toNat = f1 := ⟨_, rfl⟩
  have fp1 : mword m1 64 = Nat.toB256 f1 := by rw [← hf1]; exact af1.fp
  have lo1 : 128 ≤ f1 := hf1 ▸ af1.lo
  have fin1 : f1 ≤ m1.size := hf1 ▸ af1.fin
  have cap1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono cap1
  refine authorize (L := 66560) fork sh (ready.genesis.state s1)
    (by
      unfold signedDigest
      rw [rowView_state s1, Config.configDigestWord_state s1]
      exact ready.approval.mono (Preserves.of_state s1))
    (by decide) af1.wf fp1 af1.al (by decide) (by omega) (by omega) lo1 fin1 (by slen) (by omega) ?_
  intro a3 m3 g3 st3 code3 af3 hg3
  have so3 : sto a3 = sto b := by
    funext x k
    exact (sto_of_stor (fun y => congrFun st3 y) x k).trans (by rw [sto_state s1])
  have codeb : ∀ x, (b.getCode x).toList ≠ [] → a3.getCode x = b.getCode x := by
    intro x hx
    have h1 : (a1.getCode x).toList ≠ [] := by rw [code_eq_of_state s1]; exact hx
    rw [code3 x h1, code_eq_of_state s1]
  obtain ⟨f3, hf3⟩ : ∃ f3, (mword m3 64).toNat = f3 := ⟨_, rfl⟩
  have fp3 : mword m3 64 = Nat.toB256 f3 := by rw [← hf3]; exact af3.fp
  have lo3 : 128 ≤ f3 := hf3 ▸ af3.lo
  have fin3 : f3 ≤ m3.size := hf3 ▸ af3.fin
  have cap3 := af3.cap
  have gr3 := af3.grow
  have cm3 := calc_mono cap3
  -- the tail after the writes, for either branch
  have tail : ∀ (u : Devm) (m : Mem) (g : Nat),
      (∀ i, Kept (Config.targetId s) i → sto u s.currentTarget i = sto b s.currentTarget i) →
      (∀ x, u.getCode x = a3.getCode x) → After 66944 M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3658000 →
      Reaches prog s (St u (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) m g) t_0635_c5
        (Ret0 81920 3750000 M S G) := by
    intro u m g same codeu afu hgu
    have codeu' : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x := by
      intro x hx
      rw [codeu x, codeb x hx]
    have mgru := Manager.of_frame (by omega) ready.survivor ready.sep same codeu'
    have ghu := genesisHashes_code ready.genesis ready.sep.self codeu'
    obtain ⟨f4, hf4⟩ : ∃ f4, (mword m 64).toNat = f4 := ⟨_, rfl⟩
    have fp4 : mword m 64 = Nat.toB256 f4 := by rw [← hf4]; exact afu.fp
    have lo4 : 128 ≤ f4 := hf4 ▸ afu.lo
    have fin4 : f4 ≤ m.size := hf4 ▸ afu.fin
    have cap4 := afu.cap
    have gr4 := afu.grow
    have cm4 := calc_mono cap4
    refine Reaches.mono (finish (L := 76160) fork ready.write sh ghu mgru (by decide) afu.wf fp4 afu.al
      (by decide) (by omega) (by omega) lo4 fin4 (by slen) (by omega)) fun o h => ?_
    obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := h
    exact ⟨b5, m5, g5, e5, af5.trans (by omega) (by decide), by omega⟩
  try unfold t_0527_c107
  have push := fork.rules_push0
  fpay 30
  swalk 4
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- enable
    have en : cdw s 228 ≠ 0 := by
      intro z
      revert h
      rw [z]
      decide
    refine Catalog.guard (L := 66752) fork sh (by rw [so3]; exact ready.fresh en)
      (PresentFor.kept (ready.present en) (ready.dependency en) codeb) (by decide) af3.wf fp3 af3.al
      (by decide) (by omega) (by omega) lo3 fin3 (by omega) (by slen) (by omega) ?_
    intro a4 m4 g4 sa4 af4 hg4
    obtain ⟨f4, hf4⟩ : ∃ f4, (mword m4 64).toNat = f4 := ⟨_, rfl⟩
    have fp4 : mword m4 64 = Nat.toB256 f4 := by rw [← hf4]; exact af4.fp
    have lo4 : 128 ≤ f4 := hf4 ▸ af4.lo
    have fin4 : f4 ≤ m4.size := hf4 ▸ af4.fin
    have cap4 := af4.cap
    have gr4 := af4.grow
    have cm4 := calc_mono cap4
    refine enableWrite (L := 66944) fork ready.write sh (by decide) af4.wf fp4 af4.al (by decide) (by omega)
      (by omega) lo4 fin4 (by omega) (by slen) (by omega) ?_
    intro u m5 g5 su cu af5 hg5
    refine tail u m5 g5 ?_ ?_ (af5.trans (by omega) (by decide)) ?_
    · intro i ki
      rw [su, wrEnable_kept ki, sto_state sa4, so3]
    · intro x
      rw [cu, code_eq_of_state sa4]
    · have := calc_mono af5.cap
      omega
  · -- retire
    have en : cdw s 228 = 0 := by
      by_contra z
      have one : cdw s 228 = 1 := by omega
      revert h
      rw [one]
      decide
    refine Catalog.retire (L := 66560) fork ready.write (by decide) af3.wf fp3 af3.al (by decide) cap3 lo3 fin3
      (by slen) (by omega) ?_
    intro u m5 g5 su cu af5 hg5
    refine tail u m5 g5 ?_ ?_ (af5.trans (by omega) (by decide)) ?_
    · intro i ki
      rw [su, wrRetire_kept ki, so3]
    · exact cu
    · have := calc_mono af5.cap
      omega

/-- Entry 232 (`configure`): calldata decoding (106), the body (107), `STOP`. -/
theorem entry (fork : CoveredFork s.benvStat.fork) (ready : Ready s b) (gas : 3776000 ≤ G) :
    Reaches prog s (St b [Nat.toB256 Config.selector] startMem G) t_021e_c232
      (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have sh := ready.shape
  have dsz := sh.size
  have hsz := startSize
  unfold t_021e_c232
  fpay 33
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 106) (g := t_3d4a_c106) rfl (decode sh fork (by simp) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -, -, -, -⟩ := Config.decode run
  have hX := St.stack_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear eq1 run
  rw [hX]
  clear hX
  try unfold t_022c_c232
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 107) (g := t_0467_c107) rfl
    (body ready sb1 fork startRoom.wf startRoom.free (by omega) (by omega) (by omega) (by simp)
      (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  have k5 : calculateMemoryGasCost 81920 ≤ 20480 := by decide
  try unfold t_0231_c232
  fpay 11
  swalk 1
  exact ⟨_, ⟨_, rfl⟩, rx_stop⟩

/-- A `configure` call with valid inputs on the default path and enough gas
succeeds, with the checks, the effect and the survivor of `Config.configure`,
and its result is unique. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Config.selector) (ready : Ready s b) (gas : 3780000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Config.Authorized s b ∧ Config.Effect s b post ∧
      Manager s post (Nat.toB256 (cdw s 292)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have sh := ready.shape
  have hd := sh.head
  have dsz := sh.size
  obtain ⟨o, ⟨D, rfl⟩, run⟩ := Catalog.entry (G := b.gasLeft - (90 + 74)) fork ready (by omega)
  obtain ⟨post, ⟨ex⟩, unique⟩ := Live.succeeds (k := 232) (c := 90) (f := t_021e_c232)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩
  obtain ⟨auth, effect, mgr⟩ := Config.configure image fresh fork sel ex
  exact ⟨post, ⟨ex⟩, auth, effect, mgr, unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
