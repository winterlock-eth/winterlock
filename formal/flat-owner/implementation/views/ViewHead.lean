import FlatV.LiveHeadAll
import FlatV.ViewHeadEncode

/-! `head(uint64)`: the decoder (entry 88), `head(group)` (89) and the `Head`
encoder (90). -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm}

def headSelector : Nat := 0x6b2817f5

/-- `head(group)` in the current era: `_head(era(), group)`. -/
def headView (s : Sevm) (b : Devm) (group : Nat) : HeadWords :=
  headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget)) group

/-- `abi.encode(Head)`: digest, epoch, write count. -/
def abiHead (h : HeadWords) : Bytes := toU8 ([h.digest, h.epoch, h.writes].flatMap (be 32))

theorem headWords_small (w : Nat → Nat) (pk e g : Nat) :
    (headWords w pk e g).epoch < 2^64 ∧ (headWords w pk e g).writes < 2^64 := by
  unfold headWords
  dsimp only
  split
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩

/-- `head(group)` returns the group's head in the current era (`era()`, which
is 1 while no reset has happened): the stored digest, epoch and write count,
or for era 1's group 0 while its stored head is untouched on a created member
the computed genesis head (digest `genesisHeadOf`, epoch 0, one write). The
decoder reverts a group of 2^64 or more; `GenesisHashes` passes the two
`require(result != 0)` checks of `_genesis` on the genesis path. -/
theorem head (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = headSelector) (width : cdw s 4 < 2^64) (gh : GenesisHashes s b)
    (gas : 25000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = abiHead (headView s b (cdw s 4)) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 217) (cost := 89) (f := t_0332_c217) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_0332_c217
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl (decodeGroup fork lo hi width (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL2560⟩ : ∃ L, L = 2560 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 252 := by subst hL2560; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_0340_c217
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPubEvery_fwd (L := L) fork (gh.state sb1) hLb wf fp al hL hM (by omega) (by decide)
      (by rw [startSize]) (by simp) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, hp, fe, sa2, eq2, hin, room2, flo, fhi, _⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, by decide, by norm_num⟩ width run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  rw [sto_state sb1, genesisMaterial_state sb1] at hin
  have cm2 := calc_mono af2.cap
  have fr : mword m2 64 = Nat.toB256 fe := room2.free
  have fin : fe ≤ m2.size := by
    have := af2.fin
    rw [fr, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨K, hK⟩ : ∃ K, K = L + 96 := ⟨_, rfl⟩
  have cK : calculateMemoryGasCost K = 262 := by subst hK hL2560; decide
  have wf := af2.wf
  have al := af2.al
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have fp := fr
  try unfold t_0345_c217
  fpay 37
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.callRet (j := 90) (g := t_4229_c90) rfl
    (encodeHead (L := K) fork hin (by omega) wf fr al (by omega) (by omega) (by omega) fin (by simp)
      (by omega)) WOut.ret fun D q _ => ?_
  obtain ⟨b3, x3, m3, g3, e3, hx3, wf3, al3, top3, cap3, fp3, W, hg3⟩ := q
  cases e3
  have cm3 := calc_mono cap3
  obtain ⟨we, ww⟩ := headWords_small (sto b s.currentTarget) (genesisMaterial s b)
    (eraWord (sto b s.currentTarget)) (cdw s 4)
  rw [Nat.mod_eq_of_lt we, Nat.mod_eq_of_lt ww] at W
  refine returnFrom (g := t_01bb_c217) (f := fe) (e := fe + 96) rfl hx3 fp3 al3 (by omega) (by omega)
    top3 (by omega) (by simp) (by omega) ?_
  rw [show fe + 96 - fe = 32 * 3 by omega]
  exact read_wordsAt _ W

end Blanc.Lift.FlatSafeOwner.Views
