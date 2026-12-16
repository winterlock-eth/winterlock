import FlatV.LiveRetireStore
import FlatV.LiveSurvival
import FlatV.LiveEntry
import FlatV.Retire

/-! A `retireGroup` call with valid inputs and enough gas succeeds: the
default path, where the issuer's key is the built-in leanSPHINCS-f
(`builtinCode = 1`, index 0, height 0, a 4,660-byte proof), its row may be
era 1's genesis row 0, and the retired group may be era 1's group 0. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The inputs of a successful retirement on the default path. The signed
deadline is an input condition (`deadline`): the block time is not after it. -/
structure ReadyRetirement (s : Sevm) (b : Devm) : Prop where
  write : s.isStatic = false
  shape : RetireShape s
  deadline : s.benvStat.time.toNat ≤ deadlineOf s
  other : cdw s 4 / 2^64 ≠ cdw s 36
  issuer : Manager s b (Nat.toB256 (cdw s 4))
  survivor : Manager s b (Nat.toB256 (cdw s 100))
  sep : Untouched s b (cdw s 100) (slotOf s b)
  nonwrap : epochOf s b (slotOf s b) + 1 < 2^64
  genesis : GenesisHashes s b
  builtin : builtinCode (rowView s b (cdw s 4)).id = 1
  height : (rowView s b (cdw s 4)).height = 0
  length : cdw s (slicePos s) = 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  approval : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (rowView s b (cdw s 4)).material).toBytes ++
      ((Nat.toB256 (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s))).toBytes ++
        s.data.sliceD (proofPtr s).toNat 4660 0))

theorem genesisHashes_code {u : Devm} (gh : GenesisHashes s b) (self : (selfCode s b).toList ≠ [])
    (code : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) : GenesisHashes s u := by
  have gm : genesisMaterial s u = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [code _ self]
  exact ⟨gh.fact, by rw [gm]; exact gh.stamp⟩

/-- `retireGroup`'s body (entry 93) from the entry memory: the issuer's
checks, the verifier, the head stores, the survivor's check and the event. -/
theorem retireBody_fwd {b0 : Devm} (ready : ReadyRetirement s b) (sb : b0.state = b.state)
    (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (sz : 96 ≤ M.size)
    (hMs : M.size ≤ 128) (room : S.length ≤ 2) (gas : 3560000 ≤ G) :
    Reaches prog s (St b0 (Nat.toB256 (cdw s 100) :: Nat.toB256 (signedPos s) :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0d47_c93 (Ret0 65536 3560000 M S G) := by
  have sh := ready.shape
  have hs := sh.signer
  have hg := sh.group
  have hv := sh.survivor
  have dsz := sh.size
  have dst := sh.struct
  have hp : signedPos s < 2^64 := by omega
  have dlw : deadlineOf s < 2^64 := by
    unfold deadlineOf
    rw [Nat.mod_eq_of_lt (by omega)]
    exact sh.deadline
  have nat : (Nat.toB256 (cdw s 4)).toNat = cdw s 4 := by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have gate : Gate s b (rowView s b (cdw s 4)).id := by
    have m := ready.issuer
    unfold Manager at m
    rw [nat] at m
    exact m.2.1
  have hcm := calc_mono hMs
  have k1 : calculateMemoryGasCost 8192 ≤ 1000 := by decide
  have k2 : calculateMemoryGasCost 49152 ≤ 10000 := by decide
  have k3 : calculateMemoryGasCost 53760 ≤ 11000 := by decide
  have k4 : calculateMemoryGasCost 62976 ≤ 14000 := by decide
  refine retireCheck_fwd (L := 8192) fork hs hg (ready.genesis.state sb) ((Manager.state sb _).mpr ready.issuer)
    hp dlw ready.deadline ready.other (by decide) wf fp al (by decide) (by omega) (by decide) (by decide) sz
    (by slen) (by omega) ?_
  intro a1 m1 g1 sa1 af1 hg1
  have s1 : a1.state = b.state := sa1.trans sb
  obtain ⟨f1, hf1⟩ : ∃ f1, (mword m1 64).toNat = f1 := ⟨_, rfl⟩
  have fp1 : mword m1 64 = Nat.toB256 f1 := by rw [← hf1]; exact af1.fp
  have lo1 : 128 ≤ f1 := hf1 ▸ af1.lo
  have fin1 : f1 ≤ m1.size := hf1 ▸ af1.fin
  have cap1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono cap1
  refine retireVerify_fwd (L := 49152) fork sh hs hg (ready.genesis.state s1) ready.length
    (by rw [rowView_state s1]; exact gate_of_state gate s1)
    (by rw [rowView_state s1]; exact ready.builtin) (by rw [rowView_state s1]; exact ready.height)
    ((extHash_state s1 _).trans ready.pinned)
    (by rw [rowView_state s1, retireDigestWord_state s1]; exact ready.approval.same s1)
    (by decide) af1.wf fp1 af1.al (by decide) (by omega) (by omega) lo1 fin1 (by slen) (by omega) ?_
  intro a3 m3 g3 st3 code3 af3 hg3
  have so3 : sto a3 = sto b := by
    funext x k
    exact (sto_of_stor (fun y => congrFun st3 y) x k).trans (by rw [sto_state s1])
  obtain ⟨f3, hf3⟩ : ∃ f3, (mword m3 64).toNat = f3 := ⟨_, rfl⟩
  have fp3 : mword m3 64 = Nat.toB256 f3 := by rw [← hf3]; exact af3.fp
  have lo3 : 128 ≤ f3 := hf3 ▸ af3.lo
  have fin3 : f3 ≤ m3.size := hf3 ▸ af3.fin
  have cap3 := af3.cap
  have gr3 := af3.grow
  have cm3 := calc_mono cap3
  have gh3 : GenesisHashes s a3 := genesisHashes_code ready.genesis ready.sep.self
    (fun x hx => (code3 x (by rw [code_eq_of_state s1]; exact hx)).trans (code_eq_of_state s1 x))
  refine retireHead_fwd (L := 53760) fork ready.write hg gh3
    (by rw [so3]; exact ready.nonwrap) (by decide) af3.wf fp3 af3.al (by decide) (by omega) (by omega)
    lo3 fin3 (by slen) (by omega) ?_
  intro u m4 g4 d tg n e frame4 code4 af4 hg4
  have codeu : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x := by
    intro x hx
    have h1 : (a1.getCode x).toList ≠ [] := by rw [code_eq_of_state s1]; exact hx
    rw [code4 x, code3 x h1, code_eq_of_state s1]
  have same : ∀ i, Apart (slotOf s b) i → sto u s.currentTarget i = sto b s.currentTarget i := by
    intro i ap
    rw [frame4 i (by rw [so3]; exact ap), so3]
  have mgru := Manager.of_frame (by omega) ready.survivor ready.sep same codeu
  have ghu := genesisHashes_code ready.genesis ready.sep.self codeu
  obtain ⟨f4, hf4⟩ : ∃ f4, (mword m4 64).toNat = f4 := ⟨_, rfl⟩
  have fp4 : mword m4 64 = Nat.toB256 f4 := by rw [← hf4]; exact af4.fp
  have lo4 : 128 ≤ f4 := hf4 ▸ af4.lo
  have fin4 : f4 ≤ m4.size := hf4 ▸ af4.fin
  have cap4 := af4.cap
  have gr4 := af4.grow
  have cm4 := calc_mono cap4
  refine Reaches.mono (retireEmit_fwd (L := 62976) fork ready.write hv ghu mgru (by decide) af4.wf fp4 af4.al
    (by decide) (by omega) (by omega) lo4 fin4 (by slen) (by omega)) fun o h => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := h
  exact ⟨b5, m5, g5, e5, af5.trans (by omega) (by decide), by omega⟩

/-- Entry 220 (`retireGroup`): calldata decoding (92), the body (93), `STOP`. -/
theorem retireFront_fwd (fork : CoveredFork s.benvStat.fork) (ready : ReadyRetirement s b)
    (gas : 3580000 ≤ G) :
    Reaches prog s (St b [Nat.toB256 retireSelector] startMem G) t_0304_c220 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have sh := ready.shape
  have dsz := sh.size
  have hsz := startSize
  unfold t_0304_c220
  fpay 33
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 92) (g := t_41b0_c92) rfl (decode_fwd sh fork (by simp) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -, -, -, -⟩ := decode run
  have hX := St.stack_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear eq1 run
  rw [hX]
  clear hX
  try unfold t_0312_c220
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 93) (g := t_0d47_c93) rfl
    (retireBody_fwd ready sb1 fork startRoom.wf startRoom.free (by omega) (by omega) (by omega) (by simp)
      (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  have k5 : calculateMemoryGasCost 65536 ≤ 15000 := by decide
  try unfold t_0231_c220
  fpay 11
  swalk 1
  exact ⟨_, ⟨_, rfl⟩, rx_stop⟩

/-- A `retireGroup` call with valid inputs on the default path and enough gas
succeeds, with the storage effect and the compiled checks of `retire_checked`,
and its result is unique. -/
theorem retire_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector)
    (ready : ReadyRetirement s b) (gas : 3590000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Retired s b post ∧ Checks s b post ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  have sh := ready.shape
  have hd := sh.head
  have dsz := sh.size
  obtain ⟨o, ⟨D, rfl⟩, run⟩ := retireFront_fwd (G := b.gasLeft - (89 + 74)) fork ready (by omega)
  obtain ⟨post, ⟨ex⟩, unique⟩ := succeeds (k := 220) (c := 89) (f := t_0304_c220)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩
  obtain ⟨effect, checks⟩ := retire_checked image fresh fork sel ex
  exact ⟨post, ⟨ex⟩, effect, checks, unique⟩

end Blanc.Lift.FlatSafeOwner.Live
