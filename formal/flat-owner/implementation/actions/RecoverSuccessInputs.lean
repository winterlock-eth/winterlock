import FlatV.RecoverEntry
import FlatV.ResetEffect
import FlatV.LiveRetire
import FlatV.PinnedCode
import FlatV.LiveVerifyWalk

/-! The inputs of a successful reset (the release and the acceptance as `VerifyWalk` premises;
`PreparedLsf` for both keys in the built-in leanSPHINCS-f), and what they give on the states the
walk meets: the states the two verifier
calls leave (`Reset.Observed`: the entry's storage, every nonempty code kept), the state after
`_begin`'s writes and the state after `_install`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
open Edit (put)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b a c u : Devm}

/-- The inputs of a successful reset that do not depend on the signing methods. Both signed
deadlines are input conditions (the block time is not after them). The successor group's head in
the new era is empty, and the hash words the writes produce are nonzero. -/
structure Common (s : Sevm) (b : Devm) : Prop where
  write : s.isStatic = false
  shape : ResetShape s
  releaseOpen : s.benvStat.time.toNat ≤ Reset.releaseDeadline s
  acceptOpen : s.benvStat.time.toNat ≤ Reset.acceptDeadline s
  power : Reset.Power s b
  guarded : Reset.Guarded s b
  genesis : GenesisHashes s b
  history : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0
  self : (selfCode s b).toList ≠ []
  nextGate : Gate s b (cdw s 100)
  releaseFact : Edit.factHash 3 (rowView s b (cdw s 4)).id ≠ 0
  acceptFact : Edit.factHash 4 (cdw s 100) ≠ 0
  separated : Reset.Separated s
  blank : ∀ i, i < 2 → sto b s.currentTarget (Reset.rootHead s + i) = 0
  stamp : Reset.newStamp s b ≠ 0
  date : Edit.dateHash (Edit.historyOf s b (cdw s 4)) (Reset.newStamp s b) s.benvStat.time.toNat ≠ 0

/-- The inputs of a successful reset. The release is checked by `_verify` with the issuer's
stored key and the acceptance with the successor's root key (height 0); each is a `VerifyWalk`
premise, so any method that supplies the walk (built-in leanSPHINCS-f or original leanSPHINCS,
D6, a configured adapter) can sign. The successor's profile is built in, with its pinned
verifier's code hash, so the final manager check passes. -/
structure Prepared (s : Sevm) (b : Devm) : Prop extends Common s b where
  release : VerifyWalk s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
    (rowView s b (cdw s 4)).height (Reset.resetHash s b 0 (Reset.releaseDeadline s)) 0
    (Reset.ptrAt s (Reset.releasePos s)) (Reset.lenAt s (Reset.releasePos s))
  acceptance : VerifyWalk s b (cdw s 100) (cdw s 132) 0 (Reset.resetHash s b 1 (Reset.acceptDeadline s)) 0
    (Reset.ptrAt s (Reset.acceptPos s)) (Reset.lenAt s (Reset.acceptPos s))
  nextBuiltin : builtinCode (cdw s 100) ≠ 0
  nextPinned : extHash b (Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependency).toAdr =
    Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependencyRuntime

/-- The successor profile's pinned verifier has nonempty code: its code hash is the pinned
runtime hash, which is neither 0 nor the hash of empty code. -/
theorem Prepared.verifier (p : Prepared s b) :
    (b.getCode (Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependency).toAdr).toList ≠ [] :=
  pinned_code p.nextPinned

/-! ### The built-in leanSPHINCS-f (code 1) supplies both walks -/

/-- A release by an issuer whose key is the built-in leanSPHINCS-f at height 0: a 4,660-byte
proof the pinned verifier accepts on `material ‖ resetHash(0, deadline) ‖ proof`. -/
structure ReleaseLsf (s : Sevm) (b : Devm) : Prop where
  gate : Gate s b (rowView s b (cdw s 4)).id
  builtin : builtinCode (rowView s b (cdw s 4)).id = 1
  height : (rowView s b (cdw s 4)).height = 0
  length : Reset.lenAt s (Reset.releasePos s) = Nat.toB256 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  proof : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (rowView s b (cdw s 4)).material).toBytes ++
      ((Nat.toB256 (Reset.resetHash s b 0 (Reset.releaseDeadline s))).toBytes ++
        s.data.sliceD (Reset.ptrAt s (Reset.releasePos s)).toNat 4660 0))

theorem ReleaseLsf.walk (fork : CoveredFork s.benvStat.fork) (r : ReleaseLsf s b) :
    VerifyWalk s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
      (rowView s b (cdw s 4)).height (Reset.resetHash s b 0 (Reset.releaseDeadline s)) 0
      (Reset.ptrAt s (Reset.releasePos s)) (Reset.lenAt s (Reset.releasePos s)) := by
  rw [r.length, r.height]
  exact VerifyWalk.lsf fork r.gate r.builtin (rowView_id_lt s b _) r.pinned (pinned_code r.pinned) r.proof

/-- An acceptance by a successor whose profile is the built-in leanSPHINCS-f: a 4,660-byte
proof the pinned verifier accepts on `next.material ‖ resetHash(1, deadline) ‖ proof`. -/
structure AcceptLsf (s : Sevm) (b : Devm) : Prop where
  builtin : builtinCode (cdw s 100) = 1
  length : Reset.lenAt s (Reset.acceptPos s) = Nat.toB256 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  proof : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (cdw s 132)).toBytes ++
      ((Nat.toB256 (Reset.resetHash s b 1 (Reset.acceptDeadline s))).toBytes ++
        s.data.sliceD (Reset.ptrAt s (Reset.acceptPos s)).toNat 4660 0))

theorem AcceptLsf.walk (fork : CoveredFork s.benvStat.fork) (gate : Gate s b (cdw s 100)) (r : AcceptLsf s b) :
    VerifyWalk s b (cdw s 100) (cdw s 132) 0 (Reset.resetHash s b 1 (Reset.acceptDeadline s)) 0
      (Reset.ptrAt s (Reset.acceptPos s)) (Reset.lenAt s (Reset.acceptPos s)) := by
  rw [r.length]
  exact VerifyWalk.lsf fork gate r.builtin (cdw_lt s 100) r.pinned (pinned_code r.pinned) r.proof

/-- The inputs of a successful reset on the default path: the issuer's key and the successor's
key in the built-in leanSPHINCS-f (index 0, height 0, 4,660-byte proofs). -/
structure PreparedLsf (s : Sevm) (b : Devm) : Prop extends Common s b where
  release : ReleaseLsf s b
  acceptance : AcceptLsf s b

theorem PreparedLsf.prepared (fork : CoveredFork s.benvStat.fork) (p : PreparedLsf s b) : Prepared s b where
  toCommon := p.toCommon
  release := p.release.walk fork
  acceptance := p.acceptance.walk fork p.nextGate
  nextBuiltin := by rw [p.acceptance.builtin]; decide
  nextPinned := by rw [p.acceptance.builtin]; exact p.acceptance.pinned

/-! ### States with the entry's storage and nonempty code -/

theorem obs_sto (obs : Reset.Observed b a) : sto a = sto b := by
  funext x k
  exact sto_of_stor (fun y => congrFun obs.1 y) x k

theorem obs_genesis (obs : Reset.Observed b a) (self : (selfCode s b).toList ≠ []) :
    genesisMaterial s a = genesisMaterial s b := by
  unfold genesisMaterial selfCode
  rw [obs.2 _ self]

theorem obs_resetHash {role dl : Nat} (obs : Reset.Observed b a) (self : (selfCode s b).toList ≠ []) :
    Reset.resetHash s a role dl = Reset.resetHash s b role dl := by
  have st := obs_sto obs
  have gm := obs_genesis obs self
  have pw : planWord s a = planWord s b := by
    unfold planWord; rw [st, gm]
  have rv : rowView s a (cdw s 4) = rowView s b (cdw s 4) := by
    unfold rowView rawRow genesisData storedEpoch; rw [st, gm]
  have ho : Edit.headOf s a (cdw s 4) = Edit.headOf s b (cdw s 4) := by
    unfold Edit.headOf; rw [st, gm]
  unfold Reset.resetHash
  rw [pw, rv, ho]

theorem obs_gate {id : Nat} (obs : Reset.Observed b a) (g : Gate s b id) : Gate s a id :=
  ⟨by rw [obs_sto obs]; exact g.admitted, by rw [obs_sto obs]; exact g.unretired⟩

theorem extHash_code {x y : Devm} {addr : Adr} (e : x.getCode addr = y.getCode addr)
    (ne : (y.getCode addr).toList ≠ []) : extHash x addr = extHash y addr := by
  have sz : (y.getCode addr).size ≠ 0 := by
    rw [ByteArray.size_eq_length_toList]
    exact fun h => ne (List.eq_nil_of_length_eq_zero h)
  have ny : ¬ (y.getAcct addr).Empty := fun h => sz h.1
  have nx : ¬ (x.getAcct addr).Empty := fun h => sz (by rw [← e]; exact h.1)
  unfold extHash
  rw [ite_eq_right nx, ite_eq_right ny, e]

theorem Accepts.observed {addr : Adr} {input : Bytes} (ok : Accepts s b addr input)
    (obs : Reset.Observed b a) (ne : (b.getCode addr).toList ≠ []) : Accepts s a addr input := by
  have e : a.getCode addr = b.getCode addr := obs.2 addr ne
  refine ⟨ok.depth, ?_, ok.regular, ?_⟩
  · show getDelegatedCodeAddress (a.getCode addr) = none
    rw [e]; exact ok.plain
  · have ans := ok.answer
    unfold Answers at ans ⊢
    intro msg fr keep gas
    have fr' : StaticFrame s (b.state.getCode addr) addr input msg := by
      have : a.state.getCode addr = b.state.getCode addr := e
      rw [← this]; exact fr
    refine ans msg fr' (fun z hz => ?_) gas
    have ez : a.getCode z = b.getCode z := obs.2 z hz
    have hz' : (a.state.getCode z).toList ≠ [] := by
      show (a.getCode z).toList ≠ []
      rw [ez]; exact hz
    rw [keep z hz']
    exact ez

theorem Observed.trans' {d : Devm} (h1 : Reset.Observed b a) (h2 : Reset.Observed a d) : Reset.Observed b d := by
  refine ⟨h2.1.trans h1.1, fun z hz => ?_⟩
  have e1 := h1.2 z hz
  have hz' : (a.getCode z).toList ≠ [] := by rw [e1]; exact hz
  rw [h2.2 z hz', e1]

theorem Observed.ofState {d : Devm} (h : Reset.Observed b a) (st : d.state = a.state) : Reset.Observed b d :=
  ⟨(fromState st).trans h.1, fun z hz => (getCode_of_state st z).trans (h.2 z hz)⟩

/-! ### After `_begin`'s writes -/

theorem two_le (p : Prepared s b) : 2 ≤ cdw s 36 := by
  have step := p.guarded.step
  have ep := eraWord_pos (sto b s.currentTarget)
  unfold Flat.Reconcile.Bounded.Step at step
  omega

/-- Slot 0 after `_begin`: the new era in its low 64 bits. -/
theorem begun0 (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    sto c s.currentTarget 0 = put 0 64 (sto b s.currentTarget 0) (cdw s 36) := by
  have z0 : (0:Nat) ≠ mapSlot (cdw s 100) 5 % 2^256 := by simpa using p.separated.admissionEra
  rw [sc, sa]
  simp only [Reset.beginWords, Reset.beginBase, Nat.zero_mod, ite_eq_right z0, Nat.zero_ne_one, ↓reduceIte]

theorem begunEra (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    eraWord (sto c s.currentTarget) = cdw s 36 := by
  have he := p.shape.era
  have two := two_le p
  have low : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [begun0 p sa sc]; exact (Reset.put64 he).1
  unfold eraWord; rw [low, ite_eq_right (by omega)]

/-- The words `_begin` does not write. -/
theorem begunOther (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) (j : Nat)
    (z : j % 2^256 ≠ 0) (o1 : j % 2^256 ≠ 1) (k : j % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256) :
    sto c s.currentTarget j = sto b s.currentTarget j := by
  rw [sc, sa]
  simp only [Reset.beginWords, Reset.beginBase, ite_eq_right k, ite_eq_right o1, ite_eq_right z]

theorem begunBlank (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) (i : Nat) (hi : i < 2) :
    sto c s.currentTarget (Reset.rootHead s + i) = 0 := by
  have sep := p.separated
  have a0 := sep.head 0 (.inl rfl) i hi
  have a1 := sep.head 1 (.inr (.inl rfl)) i hi
  have a2 := sep.head _ (.inr (.inr rfl)) i hi
  rw [begunOther sa sc _ (fun h => a0 (by rw [h]; rfl)) (fun h => a1 (by rw [h]; rfl)) (fun h => a2 h.symm),
    p.blank i hi]

/-- `_head` of the successor group after `_begin`: the empty head of the new era. -/
theorem begunHead (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    Edit.headOf s c (cdw s 68) = ⟨0, 0, 0⟩ := by
  have two := two_le p
  have ec := begunEra p sa sc
  unfold Edit.headOf headWords
  have h0 := begunBlank p sa sc 0 (by decide)
  have h1 := begunBlank p sa sc 1 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [ec, h0, h1, Nat.zero_div, Nat.zero_mod]
  rw [ite_eq_right (by omega)]

theorem begunSlot (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    Edit.installHead (cdw s 68) (sto c s.currentTarget) = Reset.rootHead s := by
  unfold Edit.installHead; rw [begunEra p sa sc]

theorem begunApart (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    ∀ i, i < 2 → Apart (Edit.installHead (cdw s 68) (sto c s.currentTarget)) i := by
  rw [begunSlot p sa sc]
  intro i hi
  have bs : Reset.BaseSlot s i := by
    rcases (show i = 0 ∨ i = 1 by omega) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  have e0 := p.separated.head i bs 0 (by decide)
  have e1 := p.separated.head i bs 1 (by decide)
  simp only [Nat.add_zero] at e0
  exact ⟨e0, e1⟩

theorem begunPlan (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    planWord s c % 2^256 = Reset.planHash s := by
  have he := p.shape.era
  have two := two_le p
  have low : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [begun0 p sa sc]; exact (Reset.put64 he).1
  have b1 : sto c s.currentTarget 1 = Reset.planHash s := by
    rw [sc]
    simp only [Reset.beginWords, Reset.beginBase, ite_eq_right p.separated.admissionPlan]
    rfl
  unfold planWord
  rw [low, ite_eq_right (by omega), b1]
  exact Nat.mod_eq_of_lt (by unfold Reset.planHash; exact Hk_lt _)

/-- The stamp `_install` binds after `_begin`: the reset's registration stamp. -/
theorem begunStamp (p : Prepared s b) (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget)) :
    Edit.installStamp s c (cdw s 68) (Reset.rootFields s) (Edit.headOf s c (cdw s 68))
      (rowView s b (cdw s 4)).stamp (Edit.factHash 3 (rowView s b (cdw s 4)).id) (Edit.factHash 4 (cdw s 100)) =
      Reset.newStamp s b := by
  rw [begunHead p sa sc]
  unfold Edit.installStamp Edit.installContext Reset.newStamp Reset.firstContext Reset.firstHash
  rw [begunPlan p sa sc]

/-! ### After `_install` -/

/-- After the reset's writes the successor row holds a manager. -/
theorem installedManager {old prior auth acc : Nat} (p : Prepared s b)
    (sa : sto a s.currentTarget = sto b s.currentTarget)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget))
    (inst : Edit.Installed s c u (cdw s 68) (Reset.rootFields s) old prior auth acc)
    (pinned : extHash u (Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependency).toAdr =
      Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependencyRuntime) :
    Manager s u (Nat.toB256 (cdw s 68)) := by
  have sep := p.separated
  have he := p.shape.era
  have hr := p.shape.row
  have two := two_le p
  obtain ⟨c1, v, w, head, _, _, rows, mark, date, _, _⟩ := inst
  have z0 : (0:Nat) ≠ mapSlot (cdw s 100) 5 % 2^256 := by simpa using sep.admissionEra
  have o1 : (1:Nat) ≠ mapSlot (cdw s 100) 5 % 2^256 := by simpa using sep.admissionPlan
  have b0 := begun0 p sa sc
  have bk : sto c s.currentTarget (mapSlot (cdw s 100) 5) =
      put 0 64 (sto b s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36) := by
    rw [sc, sa]
    simp only [Reset.beginWords, Reset.beginBase, ↓reduceIte, ite_eq_right (Ne.symm o1), ite_eq_right (Ne.symm z0)]
  have hh := begunHead p sa sc
  have loc := begunSlot p sa sc
  rw [hh] at head rows date
  obtain ⟨_, hep, _, _, hoth⟩ := head
  rw [loc] at hep hoth
  have h0c (j : Nat) (away : ∀ i, i < 2 → j % 2^256 ≠ (Reset.rootHead s + i) % 2^256) :
      sto c1 s.currentTarget j = sto c s.currentTarget j :=
    hoth j (by simpa using away 0 (by decide)) (away 1 (by decide))
  have c10 : sto c1 s.currentTarget 0 = sto c s.currentTarget 0 :=
    h0c 0 (fun i hi => sep.head 0 (.inl rfl) i hi)
  have low0 : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [b0]; exact (Reset.put64 he).1
  have ec1 : eraWord (sto c1 s.currentTarget) = cdw s 36 := by
    unfold eraWord; rw [c10, low0, ite_eq_right (by omega)]
  rw [ec1] at rows
  obtain ⟨rrow, roth⟩ := rows
  obtain ⟨m0, moth⟩ := mark
  obtain ⟨_, _, doth⟩ := date
  have x0 := sto_lt b s.currentTarget 0
  have s0 : sto u s.currentTarget 0 = if cdw s 68 = 0 then
      2^136 * (put 0 64 (sto b s.currentTarget 0) (cdw s 36) / 2^136) +
        (2^128 * 1 + put 0 64 (sto b s.currentTarget 0) (cdw s 36) % 2^128)
      else put 0 64 (sto b s.currentTarget 0) (cdw s 36) := by
    rw [doth 0 (sep.date 0 (.inl (.inl rfl))), m0, roth 0 (sep.row 0 (.inl (.inl rfl))), c10, b0]
  have sk : sto u s.currentTarget (mapSlot (cdw s 100) 5) =
      put 0 64 (sto b s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36) := by
    rw [doth _ (sep.date _ (.inl (.inr (.inr rfl)))), moth _ (fun h => z0 (by rw [← h])),
      roth _ (sep.row _ (.inl (.inr (.inr rfl)))), h0c _ (sep.head _ (.inr (.inr rfl))), bk]
  have hz1 : (Reset.rootHead s + 1) % 2^256 ≠ 0 := by
    have := sep.head 0 (.inl rfl) 1 (by decide)
    simp only [Nat.zero_mod] at this
    exact fun h => this h.symm
  have sh1 : sto u s.currentTarget (Reset.rootHead s + 1) = sto c1 s.currentTarget (Reset.rootHead s + 1) := by
    rw [doth _ (sep.date _ (.inr (.inr rfl))), moth _ hz1, roth _ (sep.row _ (.inr (.inr rfl)))]
  have era0 : sto u s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [s0]; split <;> simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero,
      Nat.reducePow] at x0 he ⊢ <;> omega
  have eu : eraWord (sto u s.currentTarget) = cdw s 36 := by
    unfold eraWord; rw [era0, ite_eq_right (by omega)]
  have key : loadData (sto u s.currentTarget) (mapSlot (cdw s 68) 3) =
      ⟨cdw s 100, cdw s 132, 0, 0, 0, 3,
        Edit.installStamp s c1 (cdw s 68) (Reset.rootFields s) ⟨0, 0, 0⟩ prior auth acc, cdw s 36, 0⟩ := by
    rw [Reset.loadData_congr (w' := sto v s.currentTarget) ?_, rrow]
    · simp [Reset.rootFields]
    intro i hi
    have hz' : (mapSlot (cdw s 68) 3 + i) % 2^256 ≠ 0 := by
      have := sep.row 0 (.inl (.inl rfl)) i hi
      simp only [Nat.zero_mod] at this
      exact fun h => this h.symm
    rw [doth _ (sep.keyDate i hi), moth _ hz']
  have epoch : storedEpoch (sto u s.currentTarget) (cdw s 68) = 0 := by
    unfold storedEpoch
    rw [eu]
    change sto u s.currentTarget (Reset.rootHead s + 1) % 2^64 = 0
    rw [sh1, hep]
  have gf : ¬ genesisFlag (sto u s.currentTarget) (cdw s 68) (eraWord (sto u s.currentTarget)) := by
    unfold genesisFlag; rw [eu]; omega
  have view : rowView s u (cdw s 68) = ⟨cdw s 100, cdw s 132, 0, 0, 0, 3,
      Edit.installStamp s c1 (cdw s 68) (Reset.rootFields s) ⟨0, 0, 0⟩ prior auth acc, cdw s 36, 0⟩ := by
    have raw : rawRow s u (cdw s 68) = ⟨cdw s 100, cdw s 132, 0, 0, 0, 3,
        Edit.installStamp s c1 (cdw s 68) (Reset.rootFields s) ⟨0, 0, 0⟩ prior auth acc, cdw s 36, 0⟩ := by
      unfold rawRow
      simp only [ite_eq_right gf]
      rw [Nat.mod_eq_of_lt hr]
      exact key
    unfold rowView
    simp [raw, epoch, eu]
    exact fun h => absurd h (by omega)
  have nat : (Nat.toB256 (cdw s 68)).toNat = cdw s 68 := by
    rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  unfold Manager Active
  rw [nat, view]
  dsimp only
  refine ⟨by decide, ⟨?_, ?_⟩, ?_⟩
  · left
    rw [sk, (Reset.put64 he).1, eu]
  · rw [sk, (Reset.put64 he).2]
    exact p.nextGate.unretired
  · show PresentFor u (cdw s 100) (profileWord (sto u s.currentTarget) (cdw s 100))
    left
    refine ⟨p.nextBuiltin, ?_⟩
    unfold profileWord
    rw [ite_eq_left p.nextBuiltin]
    exact pinned

end Blanc.Lift.FlatSafeOwner.Live.Recover
