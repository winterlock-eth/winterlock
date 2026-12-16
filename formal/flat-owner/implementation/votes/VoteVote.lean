import FlatV.VoteKey
import FlatV.LiveRetireCheck
import FlatV.LiveGenesis
import FlatV.SignStatement
import FlatV.SignQuery

/-! `_vote` (entry 137), forward, for a signing row whose key's `_verify` returns (`VerifyWalk`, any profile
whose signature method supplies it): `rowAt(row)` (100), the account,
scope, rights and operation checks, the height branch, the vote encoding
(t_2e20) and its approval statement (152 into 192), `_verify` (122), and the
return of the row's profile and stamp. The approval word is pinned on the way
with the retire folder's `statementOfRun`, the verifier's effect with
`verifyAtRun`.

The index is the signature folder's rule `Sign.Index`. A key of height 0
(leanSPHINCS-f) takes votes with `which = 0` only (the contract reverts with
`Forbidden()` otherwise): for a transaction that is operation 0 (CALL), so
`kind ≠ 1`, and the index is 0. A key of another height (a one-time tree) takes
transactions only (`kind ≠ 2`), with `start ≤ nonce < start + 2^(height-1)`,
and the index `2·(nonce - start) + which` (t_2d09, `voteTree_fwd`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A forward walk also yields the run it describes. -/
theorem Reaches.withRun {fs : List SFunc} {D : Devm} {f : SFunc} {P : Outcome → Prop}
    (h : Reaches fs s D f P) : Reaches fs s D f (fun o => P o ∧ SFunc.Run fs s D f o) := by
  obtain ⟨o, p, r⟩ := h
  exact ⟨o, ⟨p, SFunc.RunExact.toRun r⟩, r⟩

/-- Word equalities through masks and double negations. -/
macro "vw" : tactic => `(tactic| (
  first
  | rfl
  | (onorm; done)
  | (onorm; rw [Nat.mod_eq_of_lt (by omega)])
  | (onorm; simp only [and128, and128l, mask128, mask160, mask8, Nat.reducePow]; done)
  | (onorm; simp only [and128, and128l, mask128, mask160, mask8, Nat.reducePow]; rw [Nat.mod_eq_of_lt (by omega)])
  | (onorm; congr 1; omega)
  | (onorm; simp)))

/-- A test word that is zero. -/
macro "vzero" : tactic => `(tactic| (
  first
  | rfl
  | (onorm; done)
  | (onorm; simp)
  | simp
  | decide))

set_option hygiene false in
/-- Extend the vote's `WordsAt` fact by the word just written (`vw` on the value). -/
macro "vsnoc " h:ident w:term:max : tactic => `(tactic|
  replace $h := (($h).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := $w)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by vw)))

set_option hygiene false in
/-- A branch arm the literal words exclude. -/
macro "vlitbad" : tactic => `(tactic| (
  exfalso
  first
  | exact h rfl
  | (onorm at h; done)
  | (revert h; onorm; done)
  | (apply h; decide)
  | (simp at h)
  | (revert h; decide)))

set_option hygiene false in
/-- A branch arm a masked account or scope test excludes: `h` against `acc`/`nz`. -/
macro "vmaskbad" : tactic => `(tactic| (
  exfalso
  onorm at h
  first
  | omega
  | (simp only [mask160, and_160, Nat.reducePow] at h; omega)
  | (simp only [mask160, and_160, Nat.reducePow, Nat.mod_mod_of_dvd] at h; omega)))

/-- `_vote`'s result: two words (the profile and the stamp), storage and
nonempty code kept, memory grown below `L`. -/
abbrev VoteRet (L c : Nat) (b0 : Devm) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' x y m g, o = .returned (St b' (x :: y :: S) m g) ∧ b'.getStor = b0.getStor ∧
    (∀ a, (b0.getCode a).toList ≠ [] → b'.getCode a = b0.getCode a) ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem VoteRet.ret {L c : Nat} {b0 : Devm} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : VoteRet L c b0 M S G o) : ∃ D, o = .returned D := let ⟨_, _, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- Entry 152's result: the approval word, the state kept, the new free pointer
`fe` and memory below `F` kept. -/
abbrev EncRet (L c F w : Nat) (b : Devm) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' m g fe, o = .returned (St b' (Nat.toB256 w :: S) m g) ∧ b'.state = b.state ∧ After L M m ∧
    mword m 64 = Nat.toB256 fe ∧ F + 224 ≤ fe ∧ fe ≤ F + 864 ∧ Keeps M m F ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem EncRet.ret {L c F w : Nat} {b : Devm} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : EncRet L c F w b M S G o) : ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

theorem voteWords_bytes (s : Sevm) (asked : Nat) (n : B256) :
    [Sign.row s, Sign.account s, asked, (if Sign.kind s = 2 then 1 else 0), n.toNat,
      (if Sign.kind s = 2 then 0 else Sign.kind s)].flatMap (be 32) = Sign.voteBytes s asked n := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Sign.voteBytes, List.append_assoc]

/-- Entry 152: the vote encoding's length word at `F`, the free pointer past
it, its hash, then `_statementOf(Approve, row, stamp, hash)` (192). Returns the
approval word. -/
theorem encode152_fwd {F L stamp asked : Nat} {n p op : B256} (fork : CoveredFork s.benvStat.fork)
    (hp : p = Nat.toB256 (F + 224)) (hop : op = Nat.toB256 6) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 F) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hMs : M.size + 352 ≤ L) (hF : F + 2000 ≤ L) (lo : 128 ≤ F) (fin : F + 224 ≤ M.size)
    (words : WordsAt M (F + 32) [Sign.row s, Sign.account s, asked, (if Sign.kind s = 2 then 1 else 0),
      n.toNat, (if Sign.kind s = 2 then 0 else Sign.kind s)]) (hr : Sign.row s < 2^128)
    (room : S.length ≤ 60)
    (gas : 13000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (p :: Nat.toB256 stamp :: Nat.toB256 (Sign.row s) :: op :: tag :: S) M G)
      t_2eae_c152 (EncRet L 13000 F (Sign.approvalWord s b stamp asked n) b M S G) := by
  subst hp hop
  have push := fork.rules_push0
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  unfold t_2eae_c152
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (F)
  have s1 : Mw.size ≤ M.size := by omega
  clear top
  have v0 : mword Mw F = Nat.toB256 192 := vk.trans (by wv)
  have k1 : Keeps M Mw F := fun i _ h2 => kk i (Or.inl h2)
  wkeep words
  fpay 16
  fwalk 2
  wrfpt (F + 224)
  have s2 : Mw.size ≤ M.size := by omega
  clear top
  carry v0 F
  kkeep k1 M F
  wkeep words
  fpay 120
  fwalk 1
  rd (F)
  rw [v0]
  fwalk 3
  kc (F + 32) 192 66
  have hk : Bytes.keccak (Mw.read (F + 32) 192).1 = Nat.toB256 (Hk (Sign.voteBytes s asked n)) := by
    have h := kec_wordsAt _ words
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at h
    rw [voteWords_bytes] at h
    exact h
  rw [hk]
  fwalk 1
  refine Reaches.jump (g := t_37b5_c192) rfl ?_
  refine Reaches.mono (Reaches.withRun (statementOf_fwd fork (by vnum) hLb wf fp al hL (by omega)
    (by omega) (by omega) (by omega) (by slen) (by omega))) fun o ⟨h, run⟩ => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := h
  subst e1
  obtain ⟨a, m, g, fe, sa, eq, room1, flo, fhi, keep⟩ := statementOfRun (n := 0) (op := 6) fork
    ⟨wf, fp, by omega, by omega⟩ (by decide) run
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hm := St.memory_inj eq
  have sb : b1.state = b.state := (St.state_inj eq).trans sa
  subst hx
  rw [← hm] at room1 keep
  have e3 : Sign.row s % 2^256 = Sign.row s := Nat.mod_eq_of_lt (by omega)
  have e4 : Hk (Sign.voteBytes s asked n) % 2^256 = Hk (Sign.voteBytes s asked n) := Nat.mod_eq_of_lt (Hk_lt _)
  rw [e3, e4]
  unfold Sign.approvalWord
  exact ⟨b1, m1, g1, fe, rfl, sb, af1.trans (by omega) le_rfl, room1.free, flo, by omega,
    fun i h1 h2 => (keep i h1 (by omega)).trans (k1 i h1 h2), by omega⟩

/-- `_vote` from the vote encoding on (t_2e20): `abi.encode(v)` at the free
pointer, entry 152 (hash and `_statementOf`), `_verify` (122) through the
key's `VerifyWalk` with the index `I` and the `len` proof bytes at `ptr`, and the return
of the row's profile and stamp. `b0` is the state the row was read in. -/
theorem voteTail_fwd {b0 : Devm} {v x y base fe L asked I len : Nat} {n ptr i0 z1 z2 : B256}
    (fork : CoveredFork s.benvStat.fork) (sb : b.state = b0.state) (hi0 : i0 = Nat.toB256 I)
    (vote : Sign.VoteAt s M v asked n) (hvf : v + 192 ≤ fe) (hr : Sign.row s < 2^128)
    (hk : Sign.kind s ≤ 2)
    (at1 : RowAt M base fe x y (Sign.voter s b0)) (hb : 128 ≤ base)
    (walk : VerifyWalk s b0 (Sign.voter s b0).id (Sign.voter s b0).material (Sign.voter s b0).height
      (Sign.approvalDigest s b0 asked n) I ptr (Nat.toB256 len))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hMs : M.size + 1000 ≤ L) (hf : fe + 36000 ≤ L) (lo : 128 ≤ fe) (fin : fe ≤ M.size)
    (room : S.length ≤ 48)
    (gas : 3240000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (i0 :: Nat.toB256 y :: Nat.toB256 x :: z1 :: z2 :: Nat.toB256 len :: ptr ::
      Nat.toB256 v :: tag :: S) M G) t_2e20_c60 (VoteRet L 3240000 b0 M S G) := by
  subst hi0
  have push := fork.rules_push0
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have acc := Sign.account_lt s
  simp only [Nat.reducePow] at acc
  have hr' := hr
  simp only [Nat.reducePow] at hr'
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have vl := vote.lo
  have vmsg : mword M (v + 96) = Nat.toB256 (if Sign.kind s = 2 then 1 else 0) := vote.message
  unfold t_2e20_c60
  fpay 101
  fwalk 8
  rd (v)
  rw [vote.row]
  fwalk 3
  rd (x + 32)
  rw [at1.stamp]
  fwalk 2
  rdfp
  fwalk 13
  rd (v)
  rw [vote.row]
  fwalk 2
  wrt (fe + 32)
  have s1 : Mw.size ≤ M.size + 256 := by omega
  clear top
  have words : WordsAt Mw (fe + 32) [Sign.row s] := ⟨vk.trans (by vw), trivial⟩
  have K : ∀ j, j + 32 ≤ fe → mword Mw j = mword M j := fun j hj => kk j (Or.inl (by omega))
  fpay 37
  fwalk 4
  rd (v + 32)
  rw [K (v + 32) (by omega), vote.account]
  fwalk 4
  wrt (fe + 64)
  have s2 : Mw.size ≤ M.size + 256 := by omega
  clear top
  vsnoc words (Sign.account s)
  pkeep K fe
  fpay 31
  fwalk 3
  rd (v + 64)
  rw [K (v + 64) (by omega), vote.digest]
  fwalk 3
  wrt (fe + 96)
  have s3 : Mw.size ≤ M.size + 256 := by omega
  clear top
  vsnoc words asked
  pkeep K fe
  fpay 37
  fwalk 3
  rd (v + 96)
  rw [K (v + 96) (by omega), vmsg]
  fwalk 5
  wrt (fe + 128)
  have s4 : Mw.size ≤ M.size + 256 := by omega
  clear top
  vsnoc words (if Sign.kind s = 2 then 1 else 0)
  pkeep K fe
  fpay 31
  fwalk 3
  rd (v + 128)
  rw [K (v + 128) (by omega), vote.nonce]
  fwalk 3
  wrt (fe + 160)
  have s5 : Mw.size ≤ M.size + 256 := by omega
  clear top
  replace words := (words.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc
    (w := n.toNat) (by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
      exact vk.trans (toB256_toNat n).symm)
  pkeep K fe
  fpay 37
  fwalk 4
  rd (v + 160)
  rw [K (v + 160) (by omega), vote.which]
  fwalk 4
  wrt (fe + 192)
  have s6 : Mw.size ≤ M.size + 256 := by omega
  clear top
  replace words := (words.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc
    (w := if Sign.kind s = 2 then 0 else Sign.kind s) (by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
      exact vk.trans (by onorm; congr 1; split <;> omega))
  pkeep K fe
  fpay 28
  fwalk 4
  -- entry 152: the encoding's hash and the approval statement
  refine Reaches.callRet (j := 152) (g := t_2eae_c152) rfl
    (encode152_fwd (F := fe) (asked := asked) (n := n) fork (by vlit) (by vlit) hLb wf fp al hL (by omega)
      (by omega) lo (by omega) words hr (by slen) (by omega)) EncRet.ret fun D r _ => ?_
  obtain ⟨b1, m1, g1, fe1, e1, sb1, af1, fp1, flo1, fhi1, keep1, hg1⟩ := r
  cases e1
  have sb10 : b1.state = b0.state := sb1.trans sb
  rw [Sign.approvalWord_state sb]
  have hd : Sign.approvalWord s b0 (Sign.voter s b0).stamp asked n = Sign.approvalDigest s b0 asked n := rfl
  rw [hd]
  have fin1 : fe1 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have kid : mword m1 y = Nat.toB256 (Sign.voter s b0).id := by
    rw [keep1 y (by omega) (by omega), K y (by omega), at1.id]
  have kmat : mword m1 (y + 32) = Nat.toB256 (Sign.voter s b0).material := by
    rw [keep1 (y + 32) (by omega) (by omega), K (y + 32) (by omega), at1.material]
  have khgt : mword m1 (y + 128) = Nat.toB256 (Sign.voter s b0).height := by
    rw [keep1 (y + 128) (by omega) (by omega), K (y + 128) (by omega), at1.height]
  have g1m := af1.grow
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM1 := af1.cap
  have hcm := calc_mono hM1
  clear hM
  have hM := hM1
  try unfold t_2ec9_c60
  fpay 31
  fwalk 5
  -- `_verify(key, digest, index, proof)` through the key's walk
  refine Reaches.callRet (j := 122) (g := t_172d_c122) rfl
    (walk _ _ _ _ y _ L _ (Preserves.of_state sb10) (by omega) (by omega) kid kmat khgt hLb wf fp al hL hM
      (by unfold verifyRoom abiSpace; omega) fin1 (by slen) (by omega)) Ret0.ret
    fun D r run => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨_, a2, mm, gg, fe2, st2, code2, eq2, -, -, -⟩ :=
    verifyAtRun (n := 0) fork (by omega) (by omega)
      ⟨wf, fp, by omega, by unfold verifySpace abiSpace; omega⟩ run
  clear run
  have sb2 : b2.state = a2.state := St.state_inj eq2
  clear eq2
  have g2m := af2.grow
  have cm2 := calc_mono af2.cap
  have al := af2.al
  try unfold t_2ed1_c60
  fpay 67
  fwalk 2
  rd (y)
  fwalk 4
  rd (x + 32)
  fwalk 11
  refine Reaches.ret ⟨_, _, _, _, _, rfl, ?_, ?_, af2.trans (by omega) le_rfl, by omega⟩
  · rw [stor_eq_of_state sb2, st2, stor_eq_of_state sb10]
  · intro a ha
    rw [code_eq_of_state sb2, code2 a (by rw [code_eq_of_state sb10]; exact ha), code_eq_of_state sb10]

/-- `_vote`'s one-time branch (t_2d09, the row's height is not 0): the vote is
not a message, `start ≤ nonce` and `nonce - start < 2^(height - 1)` (entries
150 and 146), then the index `2·(nonce - start) + which` (146, 151, 149) and
the tail. For a transaction `which` is the operation (`kind`). The slot `z`
(the index local, 0) is replaced by the index. -/
theorem voteTree_fwd {b0 : Devm} {v x y base fe L asked I len : Nat} {n ptr z z1 z2 : B256}
    (fork : CoveredFork s.benvStat.fork) (sb : b.state = b0.state)
    (vote : Sign.VoteAt s M v asked n) (hvf : v + 192 ≤ fe) (hr : Sign.row s < 2^128)
    (hk : Sign.kind s ≤ 2) (k2 : Sign.kind s ≠ 2) (hn : n = Nat.toB256 (Sign.nonce s))
    (at1 : RowAt M base fe x y (Sign.voter s b0)) (hb : 128 ≤ base)
    (h0 : (Sign.voter s b0).height ≠ 0)
    (hst : (Sign.voter s b0).start ≤ Sign.nonce s)
    (hwin : Sign.nonce s - (Sign.voter s b0).start < 2^((Sign.voter s b0).height - 1))
    (hI : I = 2 * (Sign.nonce s - (Sign.voter s b0).start) + Sign.kind s)
    (walk : VerifyWalk s b0 (Sign.voter s b0).id (Sign.voter s b0).material (Sign.voter s b0).height
      (Sign.approvalDigest s b0 asked n) I ptr (Nat.toB256 len))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hMs : M.size + 1000 ≤ L) (hf : fe + 36000 ≤ L) (lo : 128 ≤ fe) (fin : fe ≤ M.size)
    (room : S.length ≤ 48)
    (gas : 3245000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (z :: Nat.toB256 y :: Nat.toB256 x :: z1 :: z2 :: Nat.toB256 len :: ptr ::
      Nat.toB256 v :: tag :: S) M G) t_2d09_c57 (VoteRet L 3245000 b0 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have vl := vote.lo
  have wd := Sign.rowView_widths s b0 (Sign.row s)
  change (Sign.voter s b0).rights < 256 ∧ (Sign.voter s b0).scope < 2^160 ∧ (Sign.voter s b0).height < 256 ∧
    (Sign.voter s b0).start < 2^64 at wd
  obtain ⟨-, -, hh256, hs64⟩ := wd
  have hnl : Sign.nonce s < 2^256 := cdw_lt ..
  have hw63 : 2 ^ ((Sign.voter s b0).height - 1) ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
  have hw256 : 2 ^ ((Sign.voter s b0).height - 1) < 2 ^ 256 := lt_of_le_of_lt hw63 (by decide)
  have vmsg : mword M (v + 96) = Nat.toB256 0 := by rw [vote.message]; simp only [Sign.flag, k2, ↓reduceIte]
  have vnon : mword M (v + 128) = Nat.toB256 (Sign.nonce s) := by rw [vote.nonce, hn]
  have vwh : mword M (v + 160) = Nat.toB256 (Sign.kind s) := by rw [vote.which, ite_eq_right k2]
  have hsw : mword M (y + 96) = Nat.toB256 (Sign.voter s b0).start := at1.start
  unfold t_2d09_c57
  -- the message flag (0 for a transaction)
  fpay 30
  fwalk 3
  rd (v + 96)
  rw [vmsg]
  fwalk 2
  refine Reaches.branchTo_cases (g := t_2d29_c58) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · vlitbad
  -- `nonce < start`
  try unfold t_2d13_c57
  fpay 60
  fwalk 4
  rd (y + 96)
  rw [hsw]
  fwalk 2
  rw [low64l hs64]
  fwalk 3
  rd (v + 128)
  rw [vnon]
  fwalk 1
  try unfold t_2d29_c58
  fwalk 3
  refine Reaches.branchTo_cases (g := t_2d68_c59) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exact absurd (ltCheck_zero (by vnum)) h
  -- `height - 1` (150)
  try unfold t_2d2f_c58
  fpay 60
  fwalk 5
  rd (y + 128)
  rw [at1.height]
  fwalk 4
  lsetd
  rw [show Bytes.toB256 [1] = Nat.toB256 1 by vlit]
  refine Reaches.callRet (j := 150) (g := t_4ae5_c150) rfl
    (dec150_fwd fork (by omega) hh256 (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1, hg1'⟩ := r
  cases e1
  obtain ⟨g1', eq1⟩ := Sign.decrement h0 hh256 run
  clear run
  have hx1 := pin1 eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  clear eq1
  -- `1 << (height - 1)`, then `nonce - start` (146)
  try unfold t_2d40_c58
  fpay 120
  fwalk 3
  rw [low8l (a := (Sign.voter s b0).height - 1) (by omega)]
  fwalk 3
  rw [shl1 (k := (Sign.voter s b0).height - 1) (by omega)]
  fwalk 3
  rd (y + 96)
  rw [hsw]
  fwalk 2
  rw [low64l hs64]
  fwalk 3
  rd (v + 128)
  rw [vnon]
  fwalk 4
  lsetd
  refine Reaches.callRet (j := 146) (g := t_4ab9_c146) rfl
    (sub146 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2, hg2'⟩ := r
  cases e2
  obtain ⟨g2', eq2, -⟩ := Sign.subWord run
  clear run
  have hx2 := pin1 eq2
  have sb2 : b2.state = b1.state := St.state_inj eq2
  rw [sub_lit hst hnl] at hx2
  subst hx2
  clear eq2
  -- `nonce - start < 1 << (height - 1)`
  try unfold t_2d65_c58
  fpay 40
  fwalk 3
  try unfold t_2d68_c59
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [ltCheck_one (a := Nat.toB256 (Sign.nonce s - (Sign.voter s b0).start))
      (z := Nat.toB256 (2 ^ ((Sign.voter s b0).height - 1)))
      (by rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hw256]; exact hwin)] at h
    revert h
    decide
  -- the index: `which`, `nonce - start` (146), `* 2` (151), `+` (149)
  try unfold t_2d9f_c59
  fpay 80
  fwalk 4
  rd (v + 160)
  rw [vwh]
  fwalk 2
  rw [low8l (a := Sign.kind s) (by omega)]
  fwalk 3
  rd (y + 96)
  rw [hsw]
  fwalk 2
  rw [low64l hs64]
  fwalk 3
  rd (v + 128)
  rw [vnon]
  fwalk 4
  lsetd
  refine Reaches.callRet (j := 146) (g := t_4ab9_c146) rfl
    (sub146 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨b3, x3, g3, e3, hg3, hg3'⟩ := r
  cases e3
  obtain ⟨g3', eq3, -⟩ := Sign.subWord run
  clear run
  have hx3 := pin1 eq3
  have sb3 : b3.state = b2.state := St.state_inj eq3
  rw [sub_lit hst hnl] at hx3
  subst hx3
  clear eq3
  try unfold t_2dc5_c59
  fpay 40
  fwalk 5
  refine Reaches.second_eq' (y := Nat.toB256 2) (by vlit) ?_
  refine Reaches.callRet (j := 151) (g := t_4afe_c151) rfl
    (mul151_fwd fork (by decide) (by decide) (by omega) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨b4, x4, g4, e4, hg4, hg4'⟩ := r
  cases e4
  obtain ⟨g4', eq4⟩ := Sign.twice run
  clear run
  have hx4 := pin1 eq4
  have sb4 : b4.state = b3.state := St.state_inj eq4
  subst hx4
  clear eq4
  try unfold t_2dd0_c59
  fpay 40
  fwalk 5
  lsetd
  refine Reaches.callRet (j := 149) (g := t_484e_c149) rfl
    (add149 fork (by vnum) (by slen) (by omega)) Leaf1B.ret fun D r run => ?_
  obtain ⟨b5, x5, g5, e5, hg5, hg5'⟩ := r
  cases e5
  obtain ⟨g5', eq5⟩ := plusRun run
  clear run
  have hx5 := pin1 eq5
  have sb5 : b5.state = b4.state := St.state_inj eq5
  rw [add_lit (a := Sign.kind s) (c := 2 * (Sign.nonce s - (Sign.voter s b0).start)) (by omega),
    show Sign.kind s + 2 * (Sign.nonce s - (Sign.voter s b0).start) = I by omega] at hx5
  subst hx5
  clear eq5
  try unfold t_2dda_c59
  fpay 30
  fwalk 4
  lsetd
  refine Reaches.jump (g := t_2e20_c60) rfl ?_
  refine Reaches.mono (voteTail_fwd fork (sb5.trans (sb4.trans (sb3.trans (sb2.trans (sb1.trans sb))))) rfl
    vote hvf hr hk at1 hb walk hLb wf fp al hL hMs hf lo fin room (by omega)) fun o h => ?_
  obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
  exact ⟨b', x', y', m', g', e', st', cd', af', by omega⟩

/-- `_vote` from the rights test on (t_2ca4, the right's bit on the stack):
the rights bit, `which ≤ 1`, then the height branch: at height 0 `which = 0`
and the tail with index 0, otherwise the one-time branch (`voteTree_fwd`). -/
theorem voteChecks_fwd {b0 : Devm} {v x y base fe L asked bitN I len : Nat} {n ptr bit z1 z2 : B256}
    (fork : CoveredFork s.benvStat.fork) (sb : b.state = b0.state)
    (hbit : bit = Nat.toB256 bitN) (hbn : bitN = 8 ∨ bitN = 16)
    (right : (Sign.voter s b0).rights &&& bitN ≠ 0)
    (vote : Sign.VoteAt s M v asked n) (hvf : v + 192 ≤ fe) (hr : Sign.row s < 2^128)
    (hk : Sign.kind s ≤ 2) (hn : n = Sign.voteNonce s)
    (at1 : RowAt M base fe x y (Sign.voter s b0)) (hb : 128 ≤ base)
    (index : Sign.Index s (Sign.voter s b0) I)
    (walk : VerifyWalk s b0 (Sign.voter s b0).id (Sign.voter s b0).material (Sign.voter s b0).height
      (Sign.approvalDigest s b0 asked n) I ptr (Nat.toB256 len))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hMs : M.size + 1000 ≤ L) (hf : fe + 36000 ≤ L) (lo : 128 ≤ fe) (fin : fe ≤ M.size)
    (room : S.length ≤ 48)
    (gas : 3250000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (bit :: Nat.toB256 y :: Nat.toB256 x :: z1 :: z2 :: Nat.toB256 len :: ptr ::
      Nat.toB256 v :: tag :: S) M G) t_2ca4_c55 (VoteRet L 3250000 b0 M S G) := by
  subst hbit
  have push := fork.rules_push0
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have vl := vote.lo
  have rt := (Sign.rowView_widths s b0 (Sign.row s)).1
  change (Sign.voter s b0).rights < 256 at rt
  have hh256 := (Sign.rowView_widths s b0 (Sign.row s)).2.2.1
  change (Sign.voter s b0).height < 256 at hh256
  have ale : (Sign.voter s b0).rights &&& bitN ≤ (Sign.voter s b0).rights := Nat.and_le_left
  obtain ⟨w, hwv, hw1⟩ : ∃ w, (if Sign.kind s = 2 then 0 else Sign.kind s) = w ∧ (w = 0 ∨ w = 1) :=
    ⟨_, rfl, by split <;> omega⟩
  have vwh : mword M (v + 160) = Nat.toB256 w := by rw [vote.which, hwv]
  unfold t_2ca4_c55
  fpay 54
  fwalk 4
  rd (y + 160)
  rw [at1.rights]
  fwalk 5
  unfold t_2cb0_c56
  fwalk 3
  refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    onorm at h
    simp only [mask8] at h
    omega
  try unfold t_2cb6_c56
  fpay 53
  fwalk 5
  rd (v + 160)
  rw [vwh]
  fwalk 3
  try unfold t_2cc2_c57
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · rcases hw1 with rfl | rfl <;> vlitbad
  try unfold t_2cf9_c57
  fpay 50
  fwalk 4
  rd (y + 128)
  rw [at1.height]
  fwalk 6
  by_cases h0 : (Sign.voter s b0).height = 0
  · -- height 0: `which = 0`, index 0
    rw [h0]
    refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
    · vlitbad
    obtain ⟨k1, hI⟩ : Sign.kind s ≠ 1 ∧ I = 0 := by
      rcases index with ⟨-, k1, hI⟩ | ⟨hne, -⟩
      · exact ⟨k1, hI⟩
      · exact absurd h0 hne
    have hw0 : w = 0 := by rw [← hwv]; split <;> omega
    subst hw0 hI
    try unfold t_2de1_c57
    fpay 45
    fwalk 4
    rd (v + 160)
    rw [vwh]
    fwalk 4
    refine Reaches.branchTo_cases (g := t_2e20_c60) rfl (fun h => ?_) (fun _ => ?_)
    · vlitbad
    refine Reaches.mono (voteTail_fwd fork sb (by vlit) vote hvf hr hk at1 hb walk
      hLb wf fp al hL hMs hf lo fin room (by omega)) fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af', by omega⟩
  · -- height 1 to 64: the one-time branch
    obtain ⟨k2, hst, hwin, hI⟩ : Sign.kind s ≠ 2 ∧ (Sign.voter s b0).start ≤ Sign.nonce s ∧
        Sign.nonce s - (Sign.voter s b0).start < 2^((Sign.voter s b0).height - 1) ∧
        I = 2 * (Sign.nonce s - (Sign.voter s b0).start) + Sign.kind s := by
      rcases index with ⟨hz, -⟩ | ⟨-, k2, hst, hwin, hI⟩
      · exact absurd hz h0
      · exact ⟨k2, hst, hwin, hI⟩
    refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
    swap
    · exfalso
      rw [low8l hh256] at h
      exact h0 (toB256_eq_of_lt (by omega) (by omega) ((eqCheck_ne_zero h).trans zero_b256))
    refine Reaches.mono (voteTree_fwd fork sb vote hvf hr hk k2
      (by rw [hn, Sign.voteNonce, ite_eq_right k2]) at1 hb h0 hst hwin hI walk
      hLb wf fp al hL hMs hf lo fin room (by omega)) fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af', by omega⟩

/-- `_vote` from the joined test word (t_2c8b, zero for an allowed scope): the
message flag picks the rights bit (8 for a transaction, 16 for a message). -/
theorem voteFlag_fwd {b0 : Devm} {v x y base fe L asked I len : Nat} {n ptr c z1 z2 : B256}
    (fork : CoveredFork s.benvStat.fork) (sb : b.state = b0.state) (hc : c = 0)
    (allowed : Sign.Allowed s b0) (hk : Sign.kind s ≤ 2)
    (vote : Sign.VoteAt s M v asked n) (hvf : v + 192 ≤ fe) (hr : Sign.row s < 2^128)
    (hn : n = Sign.voteNonce s)
    (at1 : RowAt M base fe x y (Sign.voter s b0)) (hb : 128 ≤ base)
    (index : Sign.Index s (Sign.voter s b0) I)
    (walk : VerifyWalk s b0 (Sign.voter s b0).id (Sign.voter s b0).material (Sign.voter s b0).height
      (Sign.approvalDigest s b0 asked n) I ptr (Nat.toB256 len))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 fe) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hMs : M.size + 1000 ≤ L) (hf : fe + 36000 ≤ L) (lo : 128 ≤ fe) (fin : fe ≤ M.size)
    (room : S.length ≤ 48)
    (gas : 3260000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (c :: Nat.toB256 y :: Nat.toB256 x :: z1 :: z2 :: Nat.toB256 len :: ptr ::
      Nat.toB256 v :: tag :: S) M G) t_2c8b_c54 (VoteRet L 3260000 b0 M S G) := by
  subst hc
  have push := fork.rules_push0
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have vl := vote.lo
  have vmsg : mword M (v + 96) = Nat.toB256 (if Sign.kind s = 2 then 1 else 0) := vote.message
  unfold t_2c8b_c54
  fpay 27
  fwalk 3
  refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exact absurd rfl h
  try unfold t_2c91_c54
  fpay 37
  fwalk 4
  rd (v + 96)
  rw [vmsg]
  fwalk 1
  by_cases k2 : Sign.kind s = 2
  · -- a message: the bit 16
    simp only [k2, ↓reduceIte]
    refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
    · vlitbad
    try unfold t_2ca1_c54
    fpay 10
    fwalk 2
    refine Reaches.mono (voteChecks_fwd (bitN := 16) fork sb (by vlit) (Or.inr rfl)
      (by have r := allowed.right; simp only [k2, ↓reduceIte] at r; exact r) vote hvf hr hk hn at1 hb index
      walk hLb wf fp al hL hMs hf lo fin room (by omega)) fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af', by omega⟩
  · -- a transaction: the bit 8
    simp only [k2, ↓reduceIte]
    refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
    swap
    · vlitbad
    try unfold t_2c9b_c54
    fpay 20
    fwalk 2
    refine Reaches.jump (g := t_2ca4_c55) rfl ?_
    refine Reaches.mono (voteChecks_fwd (bitN := 8) fork sb (by vlit) (Or.inl rfl)
      (by have r := allowed.right; simp only [k2, ↓reduceIte] at r; exact r) vote hvf hr hk hn at1 hb index
      walk hLb wf fp al hL hMs hf lo fin room (by omega)) fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af', by omega⟩

/-- `_vote(v, proof)` (entry 137) for the `len` proof bytes at `ptr` and the
vote at `v` below the free pointer: an allowed caller and row, the index rule
`Sign.Index` for the index `I` (height 0: a CALL transaction or a message;
another height: a transaction in the key's window), and `_verify` returning for
the row's key, the approval digest, `I` and the proof (`VerifyWalk`). -/
theorem vote_fwd {v f L asked I len : Nat} {n ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (vote : Sign.VoteAt s M v asked n) (hvf : v + 192 ≤ f) (hr : Sign.row s < 2^128)
    (hk : Sign.kind s ≤ 2) (allowed : Sign.Allowed s b)
    (gh : GenesisHashes s b)
    (index : Sign.Index s (Sign.voter s b) I) (hn : n = Sign.voteNonce s)
    (walk : VerifyWalk s b (Sign.voter s b).id (Sign.voter s b).material (Sign.voter s b).height
      (Sign.approvalDigest s b asked n) I ptr (Nat.toB256 len))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 30000 ≤ L) (hf : f + 45000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 48)
    (gas : 3300000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 len :: ptr :: Nat.toB256 v :: tag :: S) M G) t_2bf7_c137
      (VoteRet L 3300000 b M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have vl := vote.lo
  have acc := Sign.account_lt s
  simp only [Nat.reducePow] at acc
  have nz := allowed.caller
  have cL1 := calc_mono (show L - 8192 ≤ L by omega)
  unfold t_2bf7_c137
  fpay 42
  fwalk 8
  rd (v)
  rw [vote.row]
  fwalk 1
  -- rowAt(v.row)
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 8192) fork (by omega) hr gh wf fp al (by omega) (by omega) (by omega) lo (by slen)
      (by omega) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨a1, mm1, gg1, x, y, fe, sa1, eq1, at1, room1, flo, fhi, keep1⟩ :=
    rowLookup (n := 30000) fork ⟨wf, fp, lo, by omega⟩ hr run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  subst hx1
  rw [← hm1] at at1 room1 keep1
  clear eq1
  change RowAt m1 f fe x y (Sign.voter s b) at at1
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have vote1 : Sign.VoteAt s m1 v asked n :=
    ⟨vote.lo, (keep1 v vl (by omega)).trans vote.row, (keep1 (v + 32) (by omega) (by omega)).trans vote.account,
      (keep1 (v + 64) (by omega) (by omega)).trans vote.digest,
      (keep1 (v + 96) (by omega) (by omega)).trans vote.message,
      (keep1 (v + 128) (by omega) (by omega)).trans vote.nonce,
      (keep1 (v + 160) (by omega) (by omega)).trans vote.which⟩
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
  -- the account
  try unfold t_2c06_c137
  fpay 65
  fwalk 2
  rd (x)
  rw [at1.ptr]
  fwalk 3
  rd (v + 32)
  rw [vote1.account]
  fwalk 9
  refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun h => ?_)
  swap
  · vmaskbad
  -- the scope: open, or the account
  try unfold t_2c2e_c137
  fpay 55
  fwalk 4
  rd (y + 64)
  rw [at1.scope]
  rcases allowed.scope with hs0 | hsa
  · rw [hs0]
    fwalk 7
    refine Reaches.branchTo_cases (g := t_2c8b_c54) rfl (fun h => ?_) (fun _ => ?_)
    · vlitbad
    refine Reaches.mono (voteFlag_fwd fork sb1 (by vzero) allowed hk vote1 (by omega) hr hn at1 (by omega)
      index walk hLb wf fp al hL (by omega) (by omega) (by omega) fin1 (by slen) (by omega))
      fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af'.trans (by omega) le_rfl, by omega⟩
  · rw [hsa]
    fwalk 7
    refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun h => ?_)
    swap
    · vmaskbad
    try unfold t_2c52_c137
    fpay 71
    fwalk 4
    rd (v + 32)
    rw [vote1.account]
    fwalk 5
    rd (y + 64)
    rw [at1.scope, hsa]
    fwalk 4
    refine Reaches.mono (voteFlag_fwd fork sb1 (by vzero) allowed hk vote1 (by omega) hr hn at1 (by omega)
      index walk hLb wf fp al hL (by omega) (by omega) (by omega) fin1 (by slen) (by omega))
      fun o h => ?_
    obtain ⟨b', x', y', m', g', e', st', cd', af', hg'⟩ := h
    exact ⟨b', x', y', m', g', e', st', cd', af'.trans (by omega) le_rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
