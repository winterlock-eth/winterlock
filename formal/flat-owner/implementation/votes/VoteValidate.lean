import FlatV.VoteNonce
import FlatV.VoteDigest

/-! `_validate(digest, envelope)` (entry 126), forward: the envelope's split
(188), its digest (189) equal to the asked one, the nonce check, the vote in
memory, and `_vote` (137) on the default path. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_validate`'s return: no word, storage and nonempty code as at `b0`,
memory grown below `L`. -/
abbrev ValRet (L c : Nat) (b0 : Devm) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ b'.getStor = b0.getStor ∧ Sign.CodeKept b0 b' ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem ValRet.ret {L c : Nat} {b0 : Devm} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : ValRet L c b0 M S G o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

theorem message_flag (s : Sevm) : Nat.toB256 (if Sign.message s then 1 else 0) = Sign.flag s := by
  unfold Sign.message Sign.flag
  simp only [decide_eq_true_eq]

theorem flag_flag (s : Sevm) : B256.eqCheck (B256.eqCheck (Sign.flag s) 0) 0 = Sign.flag s := by
  unfold Sign.flag
  split <;> decide

/-- The digest's length condition: the envelope holds the signed words. -/
theorem size_bound (sp : Split s) : (if Sign.message s then 96 else 384) ≤ Sign.size s := by
  have f := sp.fits
  unfold Sign.start at f
  cases hm : Sign.message s with
  | false =>
    have k2 : Sign.kind s ≠ 2 := by
      intro e
      unfold Sign.message at hm
      rw [e] at hm
      exact absurd hm (by decide)
    rw [ite_eq_right k2] at f
    rw [ite_eq_right (by decide : ¬ (false = true))]
    omega
  | true =>
    have k2 : Sign.kind s = 2 := by
      unfold Sign.message at hm
      exact of_decide_eq_true hm
    rw [ite_eq_left k2] at f
    rw [ite_eq_left (rfl : true = true)]
    omega

set_option hygiene false in
/-- The message flag `kind & 255 == 2`. -/
macro "vflag" : tactic => `(tactic| (
  rw [message_flag]
  unfold Sign.flag
  first
  | (onorm; done)
  | (onorm; split <;> simp_all)
  | (by_cases k2 : Sign.kind s = 2 <;> simp only [k2, ↓reduceIte] <;> onorm <;> omega)))

theorem size_le {a c d X : Nat} (h : a ≤ max c d) (hc : c ≤ X) (hd : d ≤ X) : a ≤ X :=
  h.trans (Nat.max_le.mpr ⟨hc, hd⟩)

/-- The vote's last word (`which` = `w`) and the call of `_vote` (join 26 to
the return of entry 126). -/
theorem allocateCall {b0 u : Devm} {f L w : Nat} {p t : B256} (ok : Ready s b0) (su : u.getStor = b0.getStor)
    (cu : Sign.CodeKept b0 u) (fork : CoveredFork s.benvStat.fork) (hp : p.toNat = f + 160)
    (hw : w < 256) (hwv : w = if Sign.kind s = 2 then 0 else Sign.kind s)
    (v0 : mword M f = Nat.toB256 (Sign.row s)) (v1 : mword M (f + 32) = Nat.toB256 (Sign.account s))
    (v2 : mword M (f + 64) = Nat.toB256 (Sign.asked s)) (v3 : mword M (f + 96) = Sign.flag s)
    (v4 : mword M (f + 128) = Sign.voteNonce s)
    (eL : L = 49152) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 (f + 192)) (al : M.size % 32 = 0)
    (small : M.size ≤ 1400) (fsmall : f ≤ 1100) (lo : 128 ≤ f) (room : S.length ≤ 30)
    (gas : 3301000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St u (Nat.toB256 w :: p :: Nat.toB256 f ::
      tag :: Sign.voteNonce s :: Sign.flag s :: Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
      Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: Nat.toB256 (Sign.size s) ::
      Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) :: t :: S) M G) t_1634_c26
      (ValRet L 3301000 b0 M S G) := by
  have push := fork.rules_push0
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have sp := ok.split
  have hk := sp.kind
  have hr := sp.row
  have hpp : Sign.proofPtr s < 2^66 := by
    have := sp.ptr
    unfold Sign.proofPtr Sign.start
    split <;> omega
  obtain ⟨v, dg, gh, gate, hash, allowed⟩ := ok.keep su cu
  unfold t_1634_c26
  fpay 20
  fwalk 3
  refine Reaches.top_eq (y := Nat.toB256 w) (by vw) ?_
  fwalk 1
  wrt (f + 160)
  have s1 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  carry v0 f
  carry v1 (f + 32)
  carry v2 (f + 64)
  carry v3 (f + 96)
  carry v4 (f + 128)
  have v5 : mword Mw (f + 160) = Nat.toB256 (if Sign.kind s = 2 then 0 else Sign.kind s) := by rw [vk, hwv]
  fpay 27
  fwalk 3
  rw [ok.length]
  refine Reaches.callRet (j := 137) (g := t_2bf7_c137) rfl
    (vote_fwd (asked := Sign.asked s) (n := Sign.voteNonce s) fork ⟨lo, v0, v1, v2, v3, v4, v5⟩ le_rfl hr hk ok.lane
      allowed gh (by rw [v]; exact gate) (by rw [v]; exact ok.builtin) (by rw [v]; exact ok.height) hash
      (by
        rw [v, show Sign.approvalDigest s u (Sign.asked s) (Sign.voteNonce s) = Sign.signedDigest s u from rfl, dg,
          toNat_toB256', Nat.mod_eq_of_lt (by omega)]
        exact ok.approval u su cu)
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega))
    VoteRet.ret fun D r _ => ?_
  obtain ⟨b2, x2, y2, m2, g2, e2, st2, cd2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_1640_c26
  fpay 41
  fwalk 12
  exact Reaches.ret ⟨b2, m2, _, rfl, st2.trans su, Sign.CodeKept.trans cu cd2,
    af2.trans (by omega) le_rfl, by omega⟩

/-- Join 25: the vote's six words at the free pointer, then the call of
`_vote`; `u` is the state after the nonce check. -/
theorem allocate {b0 u : Devm} {f L : Nat} (ok : Ready s b0) (su : u.getStor = b0.getStor)
    (cu : Sign.CodeKept b0 u) (fork : CoveredFork s.benvStat.fork)
    (eL : L = 49152) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (small : M.size ≤ 1024) (fsmall : f ≤ 1024) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 30)
    (gas : 3302000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St u (Sign.voteNonce s :: Sign.flag s :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) ::
      Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) :: tag :: S) M G)
      t_15d1_c25 (ValRet L 3302000 b0 M S G) := by
  have push := fork.rules_push0
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have sp := ok.split
  have hk := sp.kind
  have hr := sp.row
  have hr' := hr
  simp only [Nat.reducePow] at hr'
  have acc := Sign.account_lt s
  simp only [Nat.reducePow] at acc
  unfold t_15d1_c25
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfpt (f + 192)
  have s0 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  fpay 25
  fwalk 5
  wrt (f)
  have s1 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  have v0 : mword Mw f = Nat.toB256 (Sign.row s) := vk.trans (by vw)
  fpay 27
  fwalk 2
  refine Reaches.back (fun _ h => rx_caller (by wroom) h) ?_
  refine Reaches.top_eq (y := Nat.toB256 (Sign.account s)) (toB256_toNat _).symm ?_
  fwalk 3
  wrt (f + 32)
  have s2 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  carry v0 f
  have v1 : mword Mw (f + 32) = Nat.toB256 (Sign.account s) := vk.trans (by vw)
  fpay 22
  fwalk 4
  wrt (f + 64)
  have s3 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  carry v0 f
  carry v1 (f + 32)
  have v2 : mword Mw (f + 64) = Nat.toB256 (Sign.asked s) := vk
  fpay 28
  fwalk 6
  wrt (f + 96)
  have s4 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  carry v0 f
  carry v1 (f + 32)
  carry v2 (f + 64)
  have v3 : mword Mw (f + 96) = Sign.flag s := vk.trans (flag_flag s)
  fpay 22
  fwalk 4
  wrt (f + 128)
  have s5 : Mw.size ≤ 1400 := size_le top (by omega) (by omega)
  clear top
  carry v0 f
  carry v1 (f + 32)
  carry v2 (f + 64)
  carry v3 (f + 96)
  have v4 : mword Mw (f + 128) = Sign.voteNonce s := vk
  fpay 32
  fwalk 4
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- a transaction: `which` is the kind
    have k2 : Sign.kind s ≠ 2 := by
      intro e2
      rw [Sign.flag, ite_eq_left e2] at h
      exact absurd h (by decide)
    try unfold t_162d_c25
    fpay 14
    fwalk 2
    refine Reaches.jump (g := t_1634_c26) rfl ?_
    exact Reaches.mono (allocateCall ok su cu fork (by vnum) (by omega) (by rw [ite_eq_right k2]) v0 v1 v2 v3 v4
      eL wf fp al (by omega) (by omega) lo (by slen) (by omega)) fun o ⟨b', m', g', e', st', cd', af', hg'⟩ =>
      ⟨b', m', g', e', st', cd', af'.trans (by omega) le_rfl, by omega⟩
  · -- a message: `which` is 0
    have k2 : Sign.kind s = 2 := by
      by_contra n2
      rw [Sign.flag, ite_eq_right n2] at h
      exact h rfl
    try unfold t_1632_c25
    fwalk 2
    refine Reaches.top_eq (y := Nat.toB256 0) (by vlit) ?_
    exact Reaches.mono (allocateCall ok su cu fork (by vnum) (by omega) (by rw [ite_eq_left k2]) v0 v1 v2 v3 v4
      eL wf fp al (by omega) (by omega) lo (by slen) (by omega)) fun o ⟨b', m', g', e', st', cd', af', hg'⟩ =>
      ⟨b', m', g', e', st', cd', af'.trans (by omega) le_rfl, by omega⟩

/-- `_validate(digest, envelope)` (entry 126) on the default path, from the
free pointer 128: the split, the digest check, the nonce check and the vote.
Storage and nonempty code are kept. -/
theorem validate {b0 : Devm} (ok : Ready s b0)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b0)
    (fork : CoveredFork s.benvStat.fork) (st : b.getStor = b0.getStor) (kept : Sign.CodeKept b0 b)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (small : M.size ≤ 1024) (room : S.length ≤ 8)
    (gas : 3850000 + calculateMemoryGasCost 49152 ≤ G + calculateMemoryGasCost M.size) (bound : G < 2^256) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) ::
      tag :: S) M G) t_149c_c126 (ValRet 49152 3850000 b0 M S G) := by
  have push := fork.rules_push0
  have sp := ok.split
  have hp := sp.ptr
  have hs := sp.size
  have hk := sp.kind
  have hsz := size_bound sp
  have h384 : Sign.kind s ≠ 2 → 384 ≤ Sign.size s := by
    intro k2
    have f := sp.fits
    unfold Sign.start at f
    rw [ite_eq_right k2] at f
    omega
  have c49 := calc_mono (show 1024 ≤ 49152 by omega)
  obtain ⟨L, eL⟩ : ∃ L, L = 1024 := ⟨_, rfl⟩
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  rw [← eL] at c49
  unfold t_149c_c126
  fpay 39
  cwalk 9
  refine Reaches.callRet (j := 188) (g := t_299c_c188) rfl (split_fwd sp fork (by slen) (by omega)) LeafSB.ret
    fun D r run => ?_
  obtain ⟨g1, el, ep, rfl, -⟩ := Sign.split hp hs run
  obtain ⟨_, _, _, e0, hg0, le0⟩ := r
  have q0 := St.gas_inj (Outcome.returned_inj e0)
  try unfold t_14aa_c126
  fpay 84
  fwalk 18
  refine Reaches.top_eq (y := Nat.toB256 (if Sign.message s then 1 else 0)) (by vflag) ?_
  fwalk 2
  refine Reaches.back (fun _ h => rx_caller (by wroom) h) ?_
  refine Reaches.top_eq (y := Nat.toB256 (Sign.account s)) (toB256_toNat _).symm ?_
  fwalk 4
  refine Reaches.callRet (j := 189) (g := t_2a67_c189) rfl
    (digest_fwd (message := Sign.message s) (f := 128) fork hs hsz hLb wf fp al hL hM (by omega) le_rfl big
      (by slen) (by omega)) Ret1B.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g2, e1, af1, hg2, up2⟩ := r
  have gr1 := af1.grow
  have cg1 := calc_mono gr1
  have cm1 := calc_mono af1.cap
  cases e1
  obtain ⟨m1', gas1, eq1, room1⟩ := Sign.digest ⟨wf, fp, le_rfl, by norm_num⟩ hp hs run
  have hx1 := pin1 eq1
  have hm1 := St.memory_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  rw [← hm1] at room1
  clear eq1 run
  have st1 : b1.getStor = b0.getStor := (stor_eq_of_state sb1).trans st
  have kept1 : Sign.CodeKept b0 b1 := fun x hx => (code_eq_of_state sb1 x).trans (kept x hx)
  try unfold t_14ca_c126
  fpay 27
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · rw [← ok.digest] at h
    vlitbad
  try unfold t_1501_c126
  rw [message_flag]
  have fp1 : mword m1 64 = Nat.toB256 (if Sign.kind s = 2 then 450 else 738) := by
    have e := room1.free
    unfold Sign.message at e
    simp only [decide_eq_true_eq] at e
    exact e
  have fin1 : (if Sign.kind s = 2 then 450 else 738) ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256'] at h
    split at h <;> split <;> omega
  have cap1 := af1.cap
  refine nonceGuard (L := L) fork tx st1 kept1 h384 hp hs hLb room1.wf fp1 af1.al hL cap1 (by omega) fin1
    (by slen) (by omega) (by omega) fun u m g su cu af hg => ?_
  obtain ⟨f2, hf2⟩ : ∃ f2, (mword m 64).toNat = f2 := ⟨_, rfl⟩
  have fp2 : mword m 64 = Nat.toB256 f2 := by rw [← hf2]; exact af.fp
  have lo2 : 128 ≤ f2 := hf2 ▸ af.lo
  have fin2 : f2 ≤ m.size := hf2 ▸ af.fin
  have cap2 := af.cap
  have gr2 := af.grow
  have cm2 := calc_mono cap2
  exact Reaches.mono (allocate ok su cu fork rfl af.wf fp2 af.al (by omega) (by omega) lo2 fin2 (by slen)
    (by omega)) fun o ⟨b', m', g', e', st', cd', af', hg'⟩ =>
    ⟨b', m', g', e', st', cd', af'.trans (by omega) (by omega), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
