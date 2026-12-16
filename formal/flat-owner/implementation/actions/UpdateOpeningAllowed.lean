import FlatV.LiveBuiltin
import FlatV.EditPermission
import FlatV.EditDefs
import FlatV.EnrollmentDecode

/-! Forward walk of `_allowed(signer, target, issuer.key, next, empty)`
(entry 169, joins 38 to 44) for a request the premise `Edit.Allowed`
permits: a self-rotation that keeps the rights mask and scope, a manager
issuer, or a delegated issuance into an empty row of the issuer's group.
`_allowed` is pure: the walk ends in the caller's state with memory
unchanged. Also the calldata field readers of `Key calldata` (entries 145
and 144 with their width checks 182 and 181), used by `_valid` too. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with the arguments popped, in the caller's state `a` with memory `M` unchanged, at
most `c` spent. -/
abbrev Kept0 (a : Devm) (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ g, o = .returned (St a S M g) ∧ G ≤ g + c

theorem Kept0.ret {a : Devm} {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Kept0 a M S G c o) :
    ∃ D, o = .returned D := let ⟨_, e, _⟩ := h; ⟨_, e⟩

theorem Kept0.leaf {a : Devm} {M : Mem} {S : List B256} {G c : Nat} {o : Outcome} (h : Kept0 a M S G c o) :
    Leaf0 M S G c o := let ⟨g, e, h⟩ := h; ⟨a, g, e, h⟩

/-! ### Calldata fields of a `Key calldata` -/

/-- The `uint8` width check (entry 182). -/
theorem check8_fwd {x : Nat} (hx : x < 2^256) (w : cdw s x < 2^8) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 x :: tag :: S) M G) t_3f3c_c182 (Leaf1 M S G 200) := by
  unfold t_3f3c_c182
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The `address` width check (entry 181). -/
theorem check160_fwd {x : Nat} (hx : x < 2^256) (w : cdw s x < 2^160) (room : S.length ≤ 1000)
    (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 x :: tag :: S) M G) t_3f19_c181 (Leaf1 M S G 200) := by
  unfold t_3f19_c181
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- A `uint8` field of `Key calldata` (entry 145) at `off`, the struct's end word `last` 32 bytes on. -/
theorem field8_fwd {off : Nat} {last : B256} (hl : last.toNat = off + 32) (ho : off < 2^64)
    (w : cdw s off < 2^8) (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 990) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_47d2_c145 (Leaf1 M S G 400) := by
  obtain rfl : last = Nat.toB256 (off + 32) := by rw [← hl, toB256_toNat]
  have push := fork.rules_push0
  unfold t_47d2_c145
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_47e2_c145
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (check8_fwd (x := off) (by omega) w (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_0460_c3
  fpay 31
  cwalk 6
  exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- An `address` field of `Key calldata` (entry 144) at `off`. -/
theorem field160_fwd {off : Nat} {last : B256} (hl : last.toNat = off + 32) (ho : off < 2^64)
    (w : cdw s off < 2^160) (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 990) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4a43_c144 (Leaf1 M S G 400) := by
  obtain rfl : last = Nat.toB256 (off + 32) := by rw [← hl, toB256_toNat]
  have push := fork.rules_push0
  unfold t_4a43_c144
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4a53_c144
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (check160_fwd (x := off) (by omega) w (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_0460_c3
  fpay 31
  cwalk 6
  exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- A `uint64` field (entry 88) with a general end word. -/
theorem field64_fwd {off : Nat} {last : B256} (hl : last.toNat = off + 32) (ho : off < 2^64)
    (w : cdw s off < 2^64) (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 900) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4210_c88 (Leaf1 M S G 400) := by
  obtain rfl : last = Nat.toB256 (off + 32) := by rw [← hl, toB256_toNat]
  exact deadline_fwd ho w fork room gas

/-- What a returning entry 145 pushed: the calldata word, in the same state and memory. -/
theorem field8_run {off : Nat} {last : B256} {d : Devm} (ho : off < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_47d2_c145 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s off) :: S) M g := by
  obtain ⟨g, e, _⟩ := enrollmentArg8 run
  rw [Nat.mod_eq_of_lt ho] at e
  exact ⟨g, e⟩

theorem field160_run {off : Nat} {last : B256} {d : Devm} (ho : off < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4a43_c144 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s off) :: S) M g := by
  obtain ⟨g, e, _⟩ := enrollmentArg160 run
  rw [Nat.mod_eq_of_lt ho] at e
  exact ⟨g, e⟩

theorem field64_run {off : Nat} {last : B256} {d : Devm} (ho : off < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4210_c88 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s off) :: S) M g := by
  obtain ⟨g, e, _⟩ := enrollmentArg64 run
  rw [Nat.mod_eq_of_lt ho] at e
  exact ⟨g, e⟩

set_option hygiene false in
/-- Close an arm whose branch word `h` contradicts the facts in context. -/
macro "wbkill" : tactic => `(tactic| (
  exfalso
  (try onorm at h)
  (try simp only [mask8, mask160, mask64, and128l, and64l, Nat.reducePow] at h)
  (try onorm at h)
  first | done | omega | (split_ifs at h <;> omega) | (simp_all <;> omega)))

/-! ### `_allowed` -/

/-- `_allowed(signer, target, issuer.key, next, empty)` (entry 169) returns for a permitted
request: the issuer's row (`rowAt(signer)`) is in memory with its key at `y`, `empty` is set
for a target whose pre-edit stamp is zero, and `next`'s scope, height and rights words fit
their types. Pure: the caller's state and memory are unchanged. -/
theorem allowed_fwd {a : Devm} {empty : B256} {base fe x y : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (at1 : RowAt M base fe x y (Edit.lookup s b 4)) (fin : fe ≤ M.size) (al : M.size % 32 = 0)
    (big : M.size ≤ 2^32)
    (allowed : Edit.Allowed s b) (hempty : (Edit.lookup s b 36).stamp = 0 → empty ≠ 0)
    (fits : Edit.Fits s 68) (room : S.length ≤ 980) (gas : 2000 ≤ G) :
    Reaches prog s (St a (empty :: Nat.toB256 68 :: Nat.toB256 y :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_230c_c169 (Kept0 a M S G 2000) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have flds : (Edit.lookup s b 4).rights < 256 ∧ (Edit.lookup s b 4).scope < 2^160 ∧
      (Edit.lookup s b 4).height < 256 ∧ (Edit.lookup s b 4).stamp < 2^256 :=
    Edit.rowView_fields s b (cdw s 4)
  obtain ⟨hrl, hscl, -, -⟩ := flds
  have qhi := at1.qhi
  have hr := at1.rights
  have hsc := at1.scope
  have fm : cdw s 228 < 2^8 := fits.mask
  have fa : cdw s 132 < 2^160 := fits.account
  have fd : cdw s 196 < 2^8 := fits.depth
  have c1 : 1 &&& (Edit.lookup s b 4).rights = (Edit.lookup s b 4).rights &&& 1 := Nat.and_comm _ _
  have c2 : 2 &&& (Edit.lookup s b 4).rights = (Edit.lookup s b 4).rights &&& 2 := Nat.and_comm _ _
  have c12 : 12 &&& (Edit.lookup s b 4).rights = (Edit.lookup s b 4).rights &&& 12 := Nat.and_comm _ _
  have l1 : (Edit.lookup s b 4).rights &&& 1 ≤ 1 := Nat.and_le_right
  have l2 : (Edit.lookup s b 4).rights &&& 2 ≤ 2 := Nat.and_le_right
  have l12 : (Edit.lookup s b 4).rights &&& 12 ≤ 12 := Nat.and_le_right
  have hs4 : cdw s 4 / 2^64 < 2^64 := by omega
  have ht36 : cdw s 36 / 2^64 < 2^64 := by omega
  unfold Edit.Allowed at allowed
  simp only [keyWord, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod] at allowed
  unfold t_230c_c169
  fpay 45
  fwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- signer = target: a self-rotation
    have same : cdw s 4 = cdw s 36 := by
      onorm at h
      rw [Nat.and_comm, and128, Nat.and_comm, and128] at h
      omega
    rw [ite_eq_left same] at allowed
    obtain ⟨rot, eqr, eqc⟩ := allowed
    try unfold t_2338_c169
    fpay 47
    fwalk 3
    refine Reaches.mread (i' := y + 160) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hr]
    fwalk 5
    refine Reaches.branchTo_cases (g := t_2364_c38) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_2346_c169
    fpay 44
    fwalk 9
    refine Reaches.second_eq' (y := Nat.toB256 228) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 228) (by onorm) (by decide) fm fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g1, e1, hg1⟩ := q
    cases e1
    obtain ⟨g1', e1⟩ := field8_run (by decide) run
    have hg1' := St.gas_inj e1
    rw [e1]
    clear e1 run
    try unfold t_2356_c169
    fpay 58
    fwalk 6
    refine Reaches.mread (i' := y + 160) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hr]
    fwalk 4
    try unfold t_2364_c38
    fwalk 3
    refine Reaches.branchTo_cases (g := t_23ae_c39) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_236a_c38
    fpay 44
    fwalk 9
    refine Reaches.second_eq' (y := Nat.toB256 132) (by wv) ?_
    refine Reaches.callRet (j := 144) (g := t_4a43_c144) rfl
      (field160_fwd (off := 132) (by onorm) (by decide) fa fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g2, e2, hg2⟩ := q
    cases e2
    obtain ⟨g2', e2⟩ := field160_run (by decide) run
    have hg2' := St.gas_inj e2
    rw [e2]
    clear e2 run
    try unfold t_237a_c38
    fpay 58
    fwalk 6
    refine Reaches.mread (i' := y + 64) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hsc]
    fwalk 4
    try unfold t_23ae_c39
    fwalk 3
    refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
    · wbkill
    try unfold t_23e5_c39
    fpay 41
    fwalk 2
    refine Reaches.jump (g := t_24ec_c44) rfl ?_
    try unfold t_24ec_c44
    fwalk 6
    exact Reaches.ret ⟨_, rfl, by omega⟩
  · -- signer ≠ target
    have ne : cdw s 4 ≠ cdw s 36 := by
      intro eq
      apply h
      onorm
      rw [Nat.and_comm _ (cdw s 4), and128, Nat.mod_eq_of_lt hs, Nat.and_comm _ (cdw s 36),
        and128, Nat.mod_eq_of_lt ht, eq]
      simp
    rw [ite_eq_right ne] at allowed
    try unfold t_23ea_c169
    fpay 47
    fwalk 4
    refine Reaches.mread (i' := y + 160) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hr]
    fwalk 5
    refine Reaches.branchTo_cases (g := t_24ec_c44) rfl (fun h => ?_) (fun _ => ?_)
    swap
    · -- a manager issuer
      try unfold t_24ec_c44
      fpay 29
      fwalk 6
      exact Reaches.ret ⟨_, rfl, by omega⟩
    -- no MANAGE bit: delegated issuance
    have nm : (Edit.lookup s b 4).rights &&& 1 = 0 := by
      onorm at h
      omega
    obtain ⟨grp, emp, tree, tx, scope⟩ := allowed.resolve_left (by omega)
    have hemp := hempty emp
    try unfold t_23f9_c169
    fpay 71
    fwalk 17
    refine Reaches.branchTo_cases (g := t_2419_c40) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_2416_c169
    fpay 35
    fwalk 3
    try unfold t_2419_c40
    fwalk 3
    refine Reaches.branchTo_cases (g := t_2434_c41) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · exact absurd (eqCheck_ne_zero h) hemp
    try unfold t_241f_c40
    fpay 44
    fwalk 9
    refine Reaches.second_eq' (y := Nat.toB256 196) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 196) (by onorm) (by decide) fd fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g1, e1, hg1⟩ := q
    cases e1
    obtain ⟨g1', e1⟩ := field8_run (by decide) run
    have hg1' := St.gas_inj e1
    rw [e1]
    clear e1 run
    try unfold t_242f_c40
    fpay 37
    fwalk 4
    try unfold t_2434_c41
    fwalk 3
    refine Reaches.branchTo_cases (g := t_2447_c42) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_243a_c41
    fpay 59
    fwalk 4
    refine Reaches.mread (i' := y + 160) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hr]
    fwalk 6
    try unfold t_2447_c42
    fwalk 3
    refine Reaches.branchTo_cases (g := t_24b5_c43) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_244d_c42
    fpay 55
    fwalk 4
    refine Reaches.mread (i' := y + 64) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
    rw [hsc]
    fwalk 7
    refine Reaches.branchTo_cases (g := t_24b5_c43) rfl (fun h => ?_) (fun h => ?_)
    · -- a scoped issuer: next keeps its scope
      have sc0 : (Edit.lookup s b 4).scope ≠ 0 := by
        onorm at h
        simp only [mask160, Nat.reducePow] at h
        omega
      have eqc := scope.resolve_left sc0
      try unfold t_2471_c42
      fpay 44
      fwalk 9
      refine Reaches.second_eq' (y := Nat.toB256 132) (by wv) ?_
      refine Reaches.callRet (j := 144) (g := t_4a43_c144) rfl
        (field160_fwd (off := 132) (by onorm) (by decide) fa fork (by slen) (by omega)) Leaf1.ret
        fun D q run => ?_
      obtain ⟨_, _, g2, e2, hg2⟩ := q
      cases e2
      obtain ⟨g2', e2⟩ := field160_run (by decide) run
      have hg2' := St.gas_inj e2
      rw [e2]
      clear e2 run
      try unfold t_2481_c42
      fpay 58
      fwalk 6
      refine Reaches.mread (i' := y + 64) (n := _) (by onorm <;> omega) rfl al (by omega) (by wroom) ?_
      rw [hsc]
      fwalk 4
      try unfold t_24b5_c43
      fwalk 3
      refine Reaches.branchTo_cases (g := t_24ec_c44) rfl (fun h => ?_) (fun _ => ?_)
      · wbkill
      try unfold t_24ec_c44
      fpay 29
      fwalk 6
      exact Reaches.ret ⟨_, rfl, by omega⟩
    · -- an unscoped issuer
      try unfold t_24b5_c43
      fpay 27
      fwalk 3
      refine Reaches.branchTo_cases (g := t_24ec_c44) rfl (fun h' => ?_) (fun _ => ?_)
      · exfalso
        onorm at h h'
        omega
      try unfold t_24ec_c44
      fpay 29
      fwalk 6
      exact Reaches.ret ⟨_, rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.field8_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.field160_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.field64_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.allowed_fwd
