import FlatV.ViewProfileEncode

/-! `profileOf(bytes32)`: the decoder (entry 82), entry 98 (a blank return
value, then `_profile(id)`) and the `Profile` encoder (99). -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
open Flat.Storage (Profile builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm}

def profileSelector : Nat := 0x264ce8ef

/-- `abi.encode(Profile)`: adapter, runtime hash, dependency, dependency
runtime hash, parameters, one-time flag. -/
def abiProfile (q : Profile) : Bytes :=
  toU8 ([q.adapter, q.runtime, q.dependency, q.dependencyRuntime, q.parameters,
    if q.oneTime then 1 else 0].flatMap (be 32))

/-- `profileOf(id)` returns `_profile(id)` (`profileWord`): for a built-in
identifier (`builtinCode id` 1 = leanSPHINCS-f, 2 = leanSPHINCS original,
3 = D6) the constant profile, for any other identifier the six stored
words, both addresses masked to 160 bits and the flag reduced to its low
byte; inactive or unknown profiles included. -/
theorem profileOf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = profileSelector) (gas : 18000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = abiProfile (profileWord (sto b s.currentTarget) (cdw s 4)) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 226) (cost := 89) (f := t_0299_c226) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  have hid := cdw_lt s 4
  unfold t_0299_c226
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 82) (g := t_4016_c82) rfl (decodeWord fork lo hi (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL1152⟩ : ∃ L, L = 1152 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 110 := by subst hL1152; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_02a7_c226
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 98) (g := t_0a6f_c98) rfl
    (profileBlank_fwd (L := L) fork hid hLb wf fp al hL hM (by omega) (by decide) (by rw [startSize])
      (by simp) (by omega)) ProfRet.ret fun D q _ => ?_
  obtain ⟨b2, p2, m2, g2, fe, e2, sb2, af2, at2, fp2, below, fin, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  obtain ⟨K, hK⟩ : ∃ K, K = L + 192 := ⟨_, rfl⟩
  have cK : calculateMemoryGasCost K = 129 := by subst hK hL1152; decide
  have wf := af2.wf
  have al := af2.al
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have fp := fp2
  try unfold t_02ac_c226
  fpay 37
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.callRet (j := 99) (g := t_402d_c99) rfl
    (encodeProfile (L := K) fork at2 below (by omega) wf fp2 al (by omega) (by omega) (by omega) fin
      (by simp) (by omega)) WOut.ret fun D q _ => ?_
  obtain ⟨b3, x3, m3, g3, e3, hx3, wf3, al3, top3, cap3, fp3, W, hg3⟩ := q
  cases e3
  have cm3 := calc_mono cap3
  rw [Nat.mod_eq_of_lt at2.adapterBound, Nat.mod_eq_of_lt at2.dependencyBound, sto_state sb1] at W
  refine returnFrom (g := t_01bb_c226) (f := fe) (e := fe + 192) rfl hx3 fp3 al3 (by omega) (by omega)
    top3 (by omega) (by simp) (by omega) ?_
  rw [show fe + 192 - fe = 32 * 6 by omega]
  exact read_wordsAt _ W

end Blanc.Lift.FlatSafeOwner.Views
