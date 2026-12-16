import FlatV.ViewApprovalArgs

/-! `approvalDigest(Vote v)` (route 229): the decoder (entry 102), then entry
103: `abi.encode(v)` at the free pointer, its hash (165) and
`_statement(Op.Approve, v.row, body)` (128). The walk carries the six words
forward (`WordsAt`); the statement's value comes from `statementCut` on the
constructed run of entry 128. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def approvalDigestSelector : Nat := 0x22468e48

/-- The approval digest: operation 6 (`Op.Approve`), the vote's row as the
signer, the hash of the six vote words as the body. -/
def approvalDigestWord (s : Sevm) (b : Devm) : Nat :=
  statementWord s (planWord s b % 2^256) 6 (cdw s 4) ((rowView s b (cdw s 4)).stamp % 2^256)
    (Hk ((voteWords s).flatMap (be 32)))

theorem approvalDigestWord_state {a : Devm} (h : a.state = b.state) :
    approvalDigestWord s a = approvalDigestWord s b := by
  unfold approvalDigestWord
  rw [planWord_state h, rowView_state h]

/-- A return with the known word `v`, memory grown below `L`, the state's
accounts kept, at most `c` spent out of the potential. -/
abbrev RetS (L c : Nat) (B : Devm) (M : Mem) (S : List B256) (G v : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (Nat.toB256 v :: S) m g) ∧ b'.state = B.state ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetS.ret {L c v : Nat} {B : Devm} (o : Outcome) (h : RetS L c B M S G v o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `_statement(op, signer, body)` (entry 128) with its value. -/
theorem statementV {op zN body f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op < 7) (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 992 ≤ L) (hf : f + 4448 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 18)
    (gas : 38000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 body :: Nat.toB256 zN :: Nat.toB256 op :: tag :: S) M G) t_1d05_c128
      (RetS L 38000 b M S G (statementWord s (planWord s b % 2^256) op zN ((rowView s b zN).stamp % 2^256)
        (body % 2^256))) := by
  have h0 : Reaches prog s (St b (Nat.toB256 body :: Nat.toB256 zN :: Nat.toB256 op :: tag :: S) M G)
      t_1d05_c128 (Ret1 L 38000 M S G) :=
    statement_fwd fork (by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]; omega) hz gh hLb wf fp al hL hM hf
      lo fin room gas
  obtain ⟨o, h, run⟩ := h0
  obtain ⟨b', x, m, g, e, af, hg⟩ := h
  subst e
  obtain ⟨a, m', g', fe, sa, eq, -⟩ :=
    statementCut (n := 0) fork ⟨wf, fp, lo, by omega⟩ hop hz (SFunc.RunExact.toRun run).cut
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hs := St.state_inj eq
  subst hx
  exact ⟨_, ⟨b', m, g, rfl, hs.trans sa, af, hg⟩, run⟩

/-- The body hash of a six-word encoding at `f+32` (entry 165), then `_statement`. -/
theorem body6V {pv : B256} {op zN f L w0 w1 w2 w3 w4 w5 : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpv : pv = Nat.toB256 (f + 224)) (hop : op < 7) (hz : zN < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 1200 ≤ L) (hf : f + 4800 ≤ L) (lo : 128 ≤ f) (fin : f + 224 ≤ M.size)
    (W : WordsAt M (f + 32) [w0, w1, w2, w3, w4, w5]) (room : S.length ≤ 18)
    (gas : 39000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pv :: Nat.toB256 zN :: Nat.toB256 op :: tag :: S) M G) t_0a07_c165
      (RetS L 39000 b M S G (statementWord s (planWord s b % 2^256) op zN ((rowView s b zN).stamp % 2^256)
        (Hk ([w0, w1, w2, w3, w4, w5].flatMap (be 32)) % 2^256))) := by
  subst hpv
  have push := fork.rules_push0
  have hMb := hM
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  unfold t_0a07_c165
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (f)
  have s1 : Mw.size ≤ M.size := by omega
  clear top
  have v0 : mword Mw f = Nat.toB256 192 := vk.trans (by wv)
  wkeep W
  fpay 16
  fwalk 2
  wrfpt (f + 224)
  have s2 : Mw.size ≤ M.size := by omega
  clear top
  carry v0 f
  wkeep W
  fpay 400
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 192 66
  have hk := kec_wordsAt _ W
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  rw [hk]
  fwalk 1
  refine Reaches.jump (g := t_1d05_c128) rfl ?_
  refine Reaches.mono (statementV fork hop hz gh hLb wf fp al hL (by omega) (by omega) (by omega) (by omega)
    (by slen) (by omega)) fun o h => ?_
  obtain ⟨b', m, g, e, sb, af, hg⟩ := h
  exact ⟨b', m, g, e, sb, af.trans (by omega) (Nat.le_refl _), by omega⟩

set_option hygiene false in
/-- A word masked by the code's type check, the value already in range. -/
macro "mmask" : tactic => `(tactic| (onorm <;>
  (try simp only [and128, and128l, mask160, and160r, mask8, and8r, Nat.reducePow]) <;>
  first | rfl | (congr 1; omega) | (congr 1; split_ifs <;> omega)))

set_option hygiene false in
/-- `wsnoc` for a masked word. -/
macro "wsnocm " h:ident w:term:max : tactic => `(tactic|
  replace $h := (($h).keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := $w)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by mmask)))

/-- Entry 103: `abi.encode(v)` from the vote struct at `p` to the free
pointer `F`, its hash and `_statement(Op.Approve, v.row, body)`. -/
theorem approvalBody {p F L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (w4 : cdw s 4 < 2^128) (w36 : cdw s 36 < 2^160) (w100 : cdw s 100 < 2) (w164 : cdw s 164 < 2^8)
    (V : WordsAt M p (voteWords s)) (hpF : p + 192 ≤ F) (lop : 128 ≤ p)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 F) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 1500 ≤ L) (hf : F + 4800 ≤ L) (fin : F ≤ M.size)
    (room : S.length ≤ 12)
    (gas : 41000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: tag :: S) M G) t_0981_c103
      (RetS L 41000 b M S G (statementWord s (planWord s b % 2^256) 6 (cdw s 4)
        ((rowView s b (cdw s 4)).stamp % 2^256) (Hk ([cdw s 4, cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164].flatMap (be 32)) % 2^256))) := by
  have push := fork.rules_push0
  have hM0 := hM
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have V' : WordsAt M p [cdw s 4, cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164] := V
  obtain ⟨v0, v1, v2, v3, v4, v5, -⟩ := V'
  have kp : ∀ j, j + 32 ≤ F → mword M j = mword M j := fun _ _ => rfl
  unfold t_0981_c103
  fpay 200
  fwalk 7
  rd (p)
  rw [v0]
  fwalk 2
  rdfp
  fwalk 13
  rd (p)
  rw [v0]
  fwalk 2
  wrt (F + 32)
  have t1 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  have W : WordsAt Mw (F + 32) [cdw s 4] := ⟨vk.trans (by mmask), trivial⟩
  fpay 60
  fwalk 4
  rd (p + 32)
  rw [kp (p + 32) (by omega), v1]
  fwalk 4
  wrt (F + 64)
  have t2 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  wsnocm W (cdw s 36)
  fpay 60
  fwalk 3
  rd (p + 64)
  rw [kp (p + 64) (by omega), v2]
  fwalk 3
  wrt (F + 96)
  have t3 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  wsnocm W (cdw s 68)
  fpay 60
  fwalk 3
  rd (p + 96)
  rw [kp (p + 96) (by omega), v3]
  fwalk 5
  wrt (F + 128)
  have t4 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  wsnocm W (cdw s 100)
  fpay 60
  fwalk 3
  rd (p + 128)
  rw [kp (p + 128) (by omega), v4]
  fwalk 3
  wrt (F + 160)
  have t5 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  wsnocm W (cdw s 132)
  fpay 60
  fwalk 4
  rd (p + 160)
  rw [kp (p + 160) (by omega), v5]
  fwalk 4
  wrt (F + 192)
  have t6 : Mw.size ≤ M.size + 256 := by omega
  clear top
  pkeep kp F
  wsnocm W (cdw s 164)
  have W' : WordsAt Mw (F + 32) [cdw s 4, cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164] := W
  fpay 40
  fwalk 4
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body6V (op := 6) (zN := cdw s 4) fork (by wv) (by decide) w4 gh hLb wf fp al hL (by omega) (by omega)
      (by omega) (by omega) W' (by slen) (by omega)) RetS.ret fun D q _ => ?_
  obtain ⟨b1, m1, g1, e1, sb1, af1, hg1⟩ := q
  cases e1
  have cm1 := calc_mono af1.cap
  try unfold t_0a22_c11
  fpay 20
  fwalk 5
  exact Reaches.ret ⟨_, _, _, rfl, sb1, af1.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `approvalDigest(v)` returns `_statement(Op.Approve, v.row,
keccak256(abi.encode(v)))`. The decoder checks the row (`uint128`), the
voter (`address`), the flag (`bool`) and the kind (`uint8`); the selector
does not restrict the kind to the values used in a signature envelope.
Assumes `GenesisHashes` for the row lookup. -/
theorem approvalDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = approvalDigestSelector)
    (row : cdw s 4 < 2^128) (voter : cdw s 36 < 2^160) (support : cdw s 100 < 2) (kind : cdw s 164 < 2^8)
    (gh : GenesisHashes s b) (gas : 50000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (approvalDigestWord s b)) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 229) (cost := 90) (f := t_0259_c229) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  obtain ⟨L, hL6144⟩ : ∃ L, L = 6144 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have k1 : calculateMemoryGasCost L = 648 := by subst hL6144; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  unfold t_0259_c229
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 102) (g := t_3f4c_c102) rfl
    (approvalArgs (L := L) (T := 384) fork lo hi row voter support kind hLb wf fp al hL
      (by rw [startSize]; omega) (by omega) (by decide) (by rw [startSize]) (by rw [startSize]; omega)
      (by decide) (by simp) (by omega)) VoteRet.ret fun D q _ => ?_
  obtain ⟨b1, m1, g1, e1, sb1, af1, t1, fp1, V, hg1⟩ := q
  cases e1
  have cm1 := calc_mono af1.cap
  have gr1 := af1.grow
  rw [startSize] at gr1
  have fin1 : 320 ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  try unfold t_0267_c229
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 103) (g := t_0981_c103) rfl
    (approvalBody (L := L) fork (gh.state sb1) row voter support kind V (by omega) (by decide) hLb af1.wf fp1
      af1.al hL (by omega) (by omega) fin1 (by simp) (by omega)) RetS.ret fun D q _ => ?_
  obtain ⟨b2, m2, g2, e2, sb2, af2, hg2⟩ := q
  cases e2
  have cap2 := af2.cap
  have gr2 := af2.grow
  have cm2 := calc_mono cap2
  have lo2 := af2.lo
  have fin2 := af2.fin
  obtain ⟨K, hK⟩ : ∃ K, K = L + 32 := ⟨_, rfl⟩
  have kK : calculateMemoryGasCost K = 651 := by subst hK hL6144; decide
  have hv : statementWord s (planWord s b1 % 2^256) 6 (cdw s 4) ((rowView s b1 (cdw s 4)).stamp % 2^256)
      (Hk ([cdw s 4, cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164].flatMap (be 32)) % 2^256) = approvalDigestWord s b := by
    rw [← approvalDigestWord_state sb1]
    unfold approvalDigestWord voteWords
    simp only [Nat.reducePow, Hk_mod]
  rw [hv, ← toBytes_toB256]
  exact returnWord (L := K) rfl fork (by omega) af2.wf (toB256_toNat _).symm af2.al (by omega) (by omega)
    (by omega) lo2 (by omega) (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
