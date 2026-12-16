import FlatV.ViewDigestArgs
import FlatV.LiveDigest
import FlatV.ViewHeadWalk
import FlatV.RetireBody

/-! `retireDigest(signer, group, deadline)` (route 231): the decoder (entry
104), then entry 105 (`head(group)`, the body hash and `_statement`). Entry
105 is `Live.retireDigestAny_fwd` with the views head walk `viewHeadPub_fwd`
(every group, era 1's group 0 included). -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def retireDigestSelector : Nat := 0x264cbc18

/-- `retireDigest(signer, group, deadline)` (entry 105): `head(group)` for every
group, the body `abi.encode(group, head.epoch, deadline)`, its hash and
`_statement(RetireGroup, signer, body)`. -/
theorem retireDigestW_fwd {dl gN zN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 4576 ≤ L) (hf : f + 7008 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 12)
    (gas : 64000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 gN :: Nat.toB256 zN :: tag :: S) M G) t_0a28_c105
      (Ret1 L 64000 M S G) := by
  have push := fork.rules_push0
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  obtain ⟨K, hK⟩ : ∃ K, L = K + 4576 := ⟨L - 4576, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold t_0a28_c105
  fpay 42
  fwalk 9
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (viewHeadPub_fwd (L := K) fork gh (by omega) wf fp al (by omega) (by omega) (by omega) lo big (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, flo, fhi, keep1⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run
  have fp : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have wf := room1.wf
  have al := af1.al
  have grow1 := af1.grow
  have cap1 := af1.cap
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have hl := hin.lo
  have hh := hin.hi
  have gh := gh.state sb1
  try unfold t_0a39_c105
  fpay 65
  fwalk 3
  refine Reaches.mread (i' := hp + 32) (n := _) (by onorm; omega) rfl al (by omega) (by wroom) ?_
  fwalk 2
  rdfp
  fwalk 12
  wrt (fe + 32)
  have s1 : Mw.size ≤ K + 128 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 64)
  have s2 : Mw.size ≤ K + 160 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 96)
  have s3 : Mw.size ≤ K + 192 := by omega
  clear top
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body_fwd fork (by wv) (by decide) hz gh
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0979_c10
  fpay 33
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `retireDigest` returns `_statement(RetireGroup, signer, keccak(abi.encode(group,
head(group).epoch, deadline)))` for every group, era 1's group 0 included (its
head computed by `_genesis`). `GenesisHashes` covers the `require`s of the
genesis and row lookups. -/
theorem retireDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 100 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = retireDigestSelector)
    (signer : cdw s 4 < 2^128) (group : cdw s 36 < 2^64) (deadline : cdw s 68 < 2^64)
    (gh : GenesisHashes s b) (gas : 69000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (retireDigestWord s b (cdw s 4) (cdw s 36) (cdw s 68))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 231) (cost := 134) (f := t_0286_c231) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_0286_c231
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 104) (g := t_3fd6_c104) rfl
    (retireArgs fork lo hi signer group deadline (by simp) (by omega)) Args3.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL7168⟩ : ∃ L, L = 7168 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have k1 : calculateMemoryGasCost L = 770 := by subst hL7168; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_0294_c231
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 105) (g := t_0a28_c105) rfl
    (retireDigestW_fwd (L := L) fork group signer (gh.state sb1) hLb
      wf fp al hL (by rw [startSize]; omega) (by omega) (by decide) (by rw [startSize]) (by simp)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, fe, sa2, eq2, room2, flo, fhi, _⟩ :=
    digest_bytes (n := 0) fork ⟨wf, fp, by decide, by norm_num⟩ signer group run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have cm2 := calc_mono cap2
  have fpm : mword m2 64 = Nat.toB256 fe := room2.free
  have fin : fe ≤ m2.size := by
    have := af2.fin
    rw [fpm, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨K, hK⟩ : ∃ K, K = L + 32 := ⟨_, rfl⟩
  have kK : calculateMemoryGasCost K = 773 := by subst hK hL7168; decide
  rw [retireDigestWord_state sb1, ← toBytes_toB256]
  exact returnWord (L := K) rfl fork (by omega) room2.wf room2.free af2.al (by omega) (by omega) (by omega)
    room2.low (by omega) (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
