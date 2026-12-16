import FlatV.LiveActive
import FlatV.LiveCopy
import FlatV.LiveAnswer
import FlatV.LiveDecode
import FlatV.BuiltinCheck

/-! The built-in leanSPHINCS-f path of `Profiles.checkBuiltin` (entry 141, code 1):
the built-in profile is laid out (186), the pinned verifier's code hash is
checked, the index and height are 0, the proof length test passes, `key || digest || proof`
is packed (154) and `_ask` (155) makes the one STATICCALL to the pinned verifier
with the fixed 3,000,000 stipend. The verifier's answer is the premise
`Accepts` (one true word on exactly those bytes); the code hash is a premise. -/

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

/-- `MSTORE` below the cap that also keeps every byte window clear of the word. -/
theorem Reaches.mstoreB {i v : B256} {i' L : Nat} (hi : i.toNat = i') (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hin : i' + 32 ≤ L)
    (gas : 3 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ (M' : Mem) (g : Nat), M'.size % 32 = 0 → M.size ≤ M'.size → i' + 32 ≤ M'.size → M'.size ≤ L →
      g + calculateMemoryGasCost M'.size + 3 = G + calculateMemoryGasCost M.size →
      calculateMemoryGasCost M'.size ≤ calculateMemoryGasCost L →
      (Mem.Wf M → Mem.Wf M') → (Mem.Wf M → FlatSafeOwner.mword M' i' = v) →
      (Mem.Wf M → ∀ j, j + 32 ≤ i' ∨ i' + 32 ≤ j → FlatSafeOwner.mword M' j = FlatSafeOwner.mword M j) →
      (Mem.Wf M → ∀ a n, a + n ≤ i' ∨ i' + 32 ≤ a → (M'.read a n).1 = (M.read a n).1) →
      Reaches fs s (St b S M' g) f P) :
    Reaches fs s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have cap := memExt_cap (sz := 32) (i := i') al hL hM hin
  have ge := memExt_ge (n := M.size) (i := i') al (by decide : 0 < 32)
  have le := memExtSize_le al i' 32
  have cm := calc_mono cap
  have cm0 := calc_mono le
  have sz : (M.write i' v.toBytes).size = memExtSize M.size i' 32 :=
    Mem.size_write_of_size rfl al (B256.length_toBytes v)
  refine Reaches.pay (3 + (calculateMemoryGasCost (memExtSize M.size i' 32) - calculateMemoryGasCost M.size))
    (by omega) fun g eq => ?_
  refine Reaches.back (fun _ r => rx_mstoreN hi rfl rfl rfl r)
    (k _ g ?_ ?_ ?_ ?_ ?_ ?_ (fun wf => wf.write _ _) ?_ ?_ ?_)
  · rw [sz]; exact memExtSize_32 al _ _
  · rw [sz]; exact le
  · rw [sz]; exact ge
  · rw [sz]; exact cap
  · rw [sz]; omega
  · rw [sz]; exact cm
  · intro wf
    unfold FlatSafeOwner.mword
    rw [read_write_self wf (B256.length_toBytes v).symm, B256.toB256_toBytes]
  · intro wf j hj
    unfold FlatSafeOwner.mword
    rw [read_write_disj wf (by rw [B256.length_toBytes]; omega)]
  · intro wf a n h
    exact read_write_disj wf (by rw [B256.length_toBytes]; omega)

set_option hygiene false in
/-- `wr` that also carries byte windows (`kb`). -/
macro "wrb " i:term:max : tactic => `(tactic| (
  refine Reaches.mstoreB (i' := $i) (L := L) (by first | omega | (onorm <;> omega)) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk kb
  have fp := (kk wf 64 (by omega)).trans fp
  replace vk := vk wf
  replace kk := kk wf
  replace kb := kb wf
  have wf := wfk wf
  clear wfk))

set_option hygiene false in
/-- `wrfp` that also carries byte windows (`kb`). -/
macro "wrfpb " v:term:max : tactic => `(tactic| (
  refine Reaches.mstoreB (i' := 64) (L := L) (by onorm) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk kb
  have fp : FlatSafeOwner.mword Mw 64 = Nat.toB256 $v := (vk wf).trans (by first | rfl | wv)
  replace kk := kk wf
  replace kb := kb wf
  have wf := wfk wf
  clear wfk vk))

/-- One straight-line step whose instruction is matched first, then its lemma
applied. `ostep` tries every lemma in turn; in some contexts a mismatched
attempt exceeds the recursion limit, which `first` does not catch. -/
macro "sstep" : tactic => `(tactic| first
  | (show Reaches _ _ _ (SFunc.dest _) _
     refine Reaches.back (fun _ h => rx_dest h) ?_)
  | (show Reaches _ _ _ (SFunc.next (Ninst.reg (Rinst.dup _)) _) _
     refine Reaches.back (fun _ h => rx_dup rfl (by wroom) h) ?_)
  | (show Reaches _ _ _ (SFunc.next (Ninst.reg (Rinst.swap _)) _) _
     refine Reaches.back (fun _ h => rx_swap rfl h) ?_)
  | (show Reaches _ _ _ (SFunc.next (Ninst.reg Rinst.pop) _) _
     refine Reaches.back (fun _ h => rx_pop h) ?_)
  | (show Reaches _ _ _ (SFunc.next (Ninst.push [] _) _) _
     refine Reaches.back (fun _ h => rx_push0 (by assumption) (by wroom) h) ?_)
  | (show Reaches _ _ _ (SFunc.next (Ninst.push (_ :: _) _) _) _
     refine Reaches.back (fun _ h => rx_push rfl (by wroom) h) ?_)
  | refine Reaches.back (fun _ h => by
      first | ostep | refine rx_not rfl (by wroom) ?_ | refine rx_div rfl (by wroom) ?_
      exact h) ?_)

macro "swalk " n:num : tactic => `(tactic| iterate $n sstep)

theorem Reaches.top_eq {x y : B256} (h : x = y) (k : Reaches fs s (St b (y :: S) M G) f P) :
    Reaches fs s (St b (x :: S) M G) f P := h ▸ k

theorem Reaches.second_eq' {d x y : B256} (h : x = y) (k : Reaches fs s (St b (d :: y :: S) M G) f P) :
    Reaches fs s (St b (d :: x :: S) M G) f P := h ▸ k

end Blanc.Lift.Forward

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with a known word `v`, memory grown below `L`, at most `c` spent out of the potential. -/
abbrev RetW (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (v : B256) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (v :: S) m g) ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetW.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} {v : B256} (o : Outcome)
    (h : RetW L c M S G v o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- A return with a known word `v`, memory of the same size with every word from 64 on kept. -/
abbrev ScrW (M : Mem) (S : List B256) (G c : Nat) (v : B256) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (v :: S) m g) ∧ m.size = M.size ∧ Scratch M m ∧ G ≤ g + c

theorem ScrW.ret {M : Mem} {S : List B256} {G c : Nat} {v : B256} (o : Outcome)
    (h : ScrW M S G c v o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- STATICCALL with the fixed stipend, its windows inside memory, answered with `out`. -/
theorem Reaches.staticcallN {fs : List SFunc} {f : SFunc} {P : Outcome → Prop}
    {g t ii is oi os : B256} {i n : Nat} {out : Bytes}
    (hfork : CoveredFork s.benvStat.fork) (hdepth : s.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = 3000000) (hii : ii.toNat = i) (his : is.toNat = n) (hoi : oi.toNat = 0)
    (hos : os.toNat = 32) (al : M.size % 32 = 0) (hin : i + n ≤ M.size) (h32 : 32 ≤ M.size)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : s.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : Answers s b.state t.toAdr (M.read i n).1 out) (gas : 3100000 ≤ G)
    (k : ∀ d : Devm, d.returnData = out → G ≤ d.gasLeft + 3002600 →
      Reaches fs s (St d (1 :: S) ((M.extends [(i, n), (0, 32)]).write 0 (out.take 32)) d.gasLeft) f P) :
    Reaches fs s (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.next (.exec .staticcall) f) P := by
  obtain ⟨d, step, post, cost, _⟩ := call_capped (g := g) (t := t) (ii := ii) (is := is) (oi := oi) (os := os)
    (S := S) (M := M) (G := G) (b := b) (n := M.size) hfork hdepth hroom hg rfl al
    (by rw [hii, his]; exact hin) (by rw [hoi, hos]; omega) hplain hpre (by rw [hii, his]; exact hrun) gas
  refine Reaches.back (fun _ r => rx_staticcall_at hfork step post ?_) (k d post.returnData cost)
  rw [hii, his, hoi, hos]
  exact r

/-- `Profiles._ask(verifier, data, 1, true)` (entry 155) when the verifier answers
one true word on the `bytes` at `q`. -/
theorem ask155_fwd {q n : Nat} {ver : B256} {input : Bytes} (fork : CoveredFork s.benvStat.fork)
    (ok : Accepts s b ver.toAdr input) (wf : Mem.Wf M) (al : M.size % 32 = 0) (hMb : M.size ≤ 2^32)
    (lo : 96 ≤ q) (hq : mword M q = Nat.toB256 n) (hin : q + 32 + n ≤ M.size)
    (inp : (M.read (q + 32) n).1 = input) (room : S.length ≤ 100) (gas : 3110000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 1 :: Nat.toB256 1 :: Nat.toB256 q :: ver :: tag :: S) M G) t_3c21_c155
      (ScrW M S G 3010000 1) := by
  have push := fork.rules_push0
  unfold t_3c21_c155
  fpay 39
  fwalk 5
  rd (q)
  rw [hq]
  fwalk 5
  refine Reaches.staticcallN (i := q + 32) (n := n) fork ok.depth (by wroom)
    (by first | rfl | decide | onorm) (by first | rfl | (onorm <;> omega) | omega)
    (by first | rfl | (onorm <;> omega) | omega) (by first | rfl | decide | onorm)
    (by first | rfl | decide | onorm) al hin (by omega) ok.plain ok.regular
    (by rw [inp]; exact ok.answer) (by omega) fun d hrd cost => ?_
  have hl : ((toU8 (be 32 1)).take 32).length = 32 := by decide
  have size : ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)).size = M.size := by
    refine (Mem.size_write_of_size (len := 32) ?_ al hl).trans (memExtSize_of_le al (by omega))
    exact memExtsSize_two (j := 0) (t := 32) al hin (by omega)
  have m0 : mword ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) 0 = 1 := by
    unfold mword
    rw [List.take_of_length_le (by decide)]
    mem_simp
    rfl
  have sc : Scratch M ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) := by
    refine ⟨by mem_disch, fun j hj => ?_⟩
    unfold mword
    rw [List.take_of_length_le (by decide)]
    mem_simp
  generalize ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) = m' at size m0 sc ⊢
  have al' : m'.size % 32 = 0 := by rw [size]; exact al
  clear al
  have al := al'
  fpay 93
  fwalk 13
  rd (0)
  rw [m0]
  fwalk 14
  rw [hrd]
  refine Reaches.second_eq' (y := 1) (by first | decide | rfl) ?_
  exact Reaches.ret ⟨_, _, _, rfl, size, sc, by omega⟩

/-- `abi.encodePacked(key, digest, proof)` (entry 154) at `q`: the proof's `n`
calldata bytes after two words, a zero word after them. -/
theorem packed_fwd {q n f L : Nat} {ptr dg key : B256} (fork : CoveredFork s.benvStat.fork)
    (hn : n ≤ 32768) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + n + 96 ≤ L) (hq96 : 96 ≤ q) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 1000)
    (gas : 4000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 q :: Nat.toB256 n :: ptr :: dg :: key :: tag :: S) M G) t_4bc4_c154
      (RetP L 4000 M S G (q + 64 + n) f) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4bc4_c154
  fpay 17
  fwalk 3
  wr (q)
  fpay 22
  fwalk 4
  wr (q + 32)
  fpay 25
  fwalk 5
  have hr : ceilDiv n 32 ≤ 1024 := by unfold ceilDiv; split <;> omega
  refine Reaches.cdcopyP (d' := q + 64) (n' := n) (L := L) (by first | omega | (onorm <;> omega))
    (by first | omega | (onorm <;> omega)) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mc gc al grow hM top pot hcm wfk kk _
  have fp := (kk wf 64 (by omega)).trans fp
  have wf := wfk wf
  clear wfk kk top
  fpay 30
  fwalk 7
  wr (q + 64 + n)
  fpay 30
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, fp,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- The packed bytes: key, digest, then the 4,660 proof bytes. -/
theorem packed_read {m : Mem} {q : Nat} {ptr dg key : B256} (wf : Mem.Wf m) (hq : q + 4756 < 2^256) :
    ((packedImage s m (Nat.toB256 q) (Nat.toB256 4660) ptr dg key).read q 4724).1 =
      key.toBytes ++ (dg.toBytes ++ s.data.sliceD ptr.toNat 4660 0) := by
  unfold packedImage
  have a0 : (Nat.toB256 q).toNat = q := by onorm
  have a1 : (Nat.toB256 q + Nat.toB256 32).toNat = q + 32 := by onorm
  have a2 : (Nat.toB256 q + Nat.toB256 64).toNat = q + 64 := by onorm
  have a3 : (Nat.toB256 64 + (Nat.toB256 4660 + Nat.toB256 q)).toNat = q + 4724 := by onorm <;> omega
  have a4 : (Nat.toB256 4660).toNat = 4660 := by onorm
  rw [a0, a1, a2, a3, a4, show 4724 = 4660 + 64 from rfl, read_kds]
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _)]

/-- `checkBuiltin` after the packing: the length word and the free pointer are
written, `_ask` (155) calls the verifier on the packed bytes, and the answer is returned. -/
theorem tail141_fwd {f L : Nat} {ver : B256} {input : Bytes} {p0 z1 n0 pt z2 z3 dg key one : B256}
    (fork : CoveredFork s.benvStat.fork) (ok : Accepts s b ver.toAdr input)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 (f + 576)) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (fin : f + 5332 ≤ M.size) (lo : 128 ≤ f)
    (inp : (M.read (f + 576 + 32) 4724).1 = input) (room : S.length ≤ 30)
    (gas : 3120000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (f + 5332) :: ver :: Bytes.toB256 [49, 60] :: p0 :: z1 :: n0 :: pt ::
      z2 :: z3 :: dg :: key :: one :: tag :: S) M G) t_3106_c64 (RetW L 3020000 M S G 1) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_3106_c64
  fpay 38
  fwalk 3
  rdfp
  fwalk 6
  wrb (f + 576)
  have len4 : mword Mw (f + 576) = Nat.toB256 4724 := by
    rw [vk]
    onorm <;> first | (apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega) | (congr 1; omega)
  have inp3 := (kb (f + 576 + 32) 4724 (by omega)).trans inp
  fpay 16
  refine Reaches.back (fun _ h => rx_swap2 h) ?_
  refine Reaches.back (fun _ h => rx_swap1 h) ?_
  wrfpb (f + 5332)
  carry len4 (f + 576)
  have inp4 := (kb (f + 576 + 32) 4724 (by omega)).trans inp3
  fpay 27
  swalk 3
  refine Reaches.callRet (j := 155) (g := t_3c21_c155) rfl
    (ask155_fwd (q := f + 576) (n := 4724) fork ok wf al (by omega) (by omega) len4 (by omega) inp4
      (by slen) (by omega)) ScrW.ret fun D r _ => ?_
  obtain ⟨b5, m5, g5, e5, sz5, sc5, hg5⟩ := r
  cases e5
  have cm5 := congrArg calculateMemoryGasCost sz5
  try unfold t_313c_c64
  fpay 58
  swalk 5
  refine Reaches.jump (g := t_3060_c62) rfl ?_
  try unfold t_3060_c62
  swalk 10
  exact Reaches.ret ⟨_, _, _, rfl, After.of sc5.wf (by rw [sz5]; exact al) (by omega)
    ((sc5.same 64 (Nat.le_refl _)).trans fp) (by omega) (by omega) (by omega) hLb, by omega⟩

/-- `Profiles.checkBuiltin` (entry 141) for code 1 (leanSPHINCS-f): the pinned
verifier has its pinned code hash, the index and height are 0, the proof has
4,660 bytes, and the verifier answers one true word on `key || digest || proof`. -/
theorem builtin141_fwd {f L : Nat} {ptr dg key : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hash : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      (key.toBytes ++ (dg.toBytes ++ s.data.sliceD ptr.toNat 4660 0)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 30)
    (gas : 3130000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 4660 :: ptr :: Nat.toB256 0 :: Nat.toB256 0 :: dg :: key ::
      Nat.toB256 1 :: tag :: S) M G) t_306b_c141 (RetW L 3030000 M S G 1) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_306b_c141
  fpay 32
  fwalk 6
  refine Reaches.callRet (j := 186) (g := t_3504_c186) rfl
    (builtinProfile_fwd fork hLb wf fp al hL hM (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨m1', g1', room1, keep1, at1, eq1⟩ :=
    builtinProfileRun (code := 1) (n := 4900) (by decide) ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  have sb1 := St.state_inj eq1
  subst hx1 hm1
  have fp1 : mword m1 64 = Nat.toB256 (f + 576) := room1.free
  have fin1 : f + 576 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM := af1.cap
  have grow1 := af1.grow
  have hcm := calc_mono hM
  try unfold t_3076_c141
  fpay 46
  fwalk 6
  rd (f + 384 + 96)
  rw [at1.dependencyRuntime]
  fwalk 3
  rd (f + 384 + 64)
  rw [at1.dependency]
  fwalk 2
  refine Reaches.top_eq (y := Nat.toB256 (builtinProfile 1).dependency)
    (by first | decide | rfl | exact mask_dep 1) ?_
  xhash
  rw [extHash_state sb1, hash]
  fpay 26
  fwalk 2
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; first | decide | (onorm; simp)
  try unfold t_30a7_c141
  fpay 39
  fwalk 7
  refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso; revert h; first | decide | (onorm; simp)
  try unfold t_30b3_c141
  fpay 41
  fwalk 7
  refine Reaches.branchTo_cases (g := t_30cc_c63) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · first | bad | (exfalso; revert h; first | decide | (onorm; simp))
  try unfold t_30c5_c141
  fpay 44
  fwalk 6
  try unfold t_30cc_c63
  fwalk 3
  refine Reaches.branchTo_cases (g := t_30d9_c64) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · first | bad | (exfalso; revert h; first | decide | (onorm; simp))
  try unfold t_30d2_c63
  fpay 41
  fwalk 5
  try unfold t_30d9_c64
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; first | decide | (onorm; simp)
  try unfold t_30e7_c64
  fpay 79
  fwalk 5
  rd (f + 384 + 64)
  rw [at1.dependency]
  fwalk 5
  rdfp
  fwalk 9
  try simp only [List.set_cons_zero, Fin.val_zero, Fin.isValue]
  refine Reaches.second_eq' (y := Nat.toB256 (f + 576 + 32)) (by wv) ?_
  refine Reaches.callRet (j := 154) (g := t_4bc4_c154) rfl
    (packed_fwd (q := f + 576 + 32) (n := 4660) (f := f + 576) fork (by norm_num) hLb wf fp al hL hM
      (by omega) (by omega) (by omega) fin1 (by slen) (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, top2, fp2, af2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := packedEncoded run
  clear run
  have hm2 := St.memory_inj eq2
  have sb2 := St.state_inj eq2
  have inp2 : (m2.read (f + 576 + 32) 4724).1 = key.toBytes ++ (dg.toBytes ++ s.data.sliceD ptr.toNat 4660 0) := by
    rw [hm2]; exact packed_read wf (by omega)
  have hx2' : x2 = Nat.toB256 (f + 5332) := hx2.trans (congrArg Nat.toB256 (by omega))
  subst hx2'
  have ok2 : Accepts s b2 (Nat.toB256 (builtinProfile 1).dependency).toAdr
      (key.toBytes ++ (dg.toBytes ++ s.data.sliceD ptr.toNat 4660 0)) :=
    ok.same (sb2.trans ((temporalAccountAccessBase_state _ _).trans sb1))
  have cm2 := calc_mono af2.cap
  clear eq2 hm2 sb2 ok
  refine Reaches.mono (tail141_fwd (f := f) fork ok2 hLb af2.wf fp2 af2.al hL af2.cap hf
    (by omega) lo inp2 room (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by have := af2.grow; omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
