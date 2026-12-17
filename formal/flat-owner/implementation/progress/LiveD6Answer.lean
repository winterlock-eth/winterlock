import FlatV.LiveD6
import FlatV.D6Model
import FlatV.D6Verifier
import FlatV.InstallClean
import WotsEvm.Live
import Jaune.KeccakSpec

/-! `D6Verifies` without the verifier's answer as a premise.
`D6Verifies.answer` (`RootAnswer`) says that the pinned verifier returns the
root on the owner's bytes. Here it follows from the WOTS verifier proofs
(`WotsEvm.succeeds`, formal/wots-evm) once the verified runtime is at the
pinned address: the owner's bytes are the verifier's canonical input
(`D6Profile.verifier_decoded`), so `WotsEvm.Checked` holds, `WotsEvm.Ready`
holds on every covered fork, and the cost `49,843 + 261·height` (at most
66,547 for height 64) fits the 3,000,000 stipend. No premise on gas or on
the input beyond the reference acceptance is needed. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm}

/-- The verifier address of built-in profile 3 (WOTS D6). -/
def d6Dependency : Adr := (Nat.toB256 (builtinProfile 3).dependency).toAdr

theorem d6_not_precompile {fork : Fork} (covered : CoveredFork fork) :
    ¬ (Fork.ruleSet fork).isPrecomp d6Dependency :=
  covered.cases (motive := fun f => ¬ (Fork.ruleSet f).isPrecomp d6Dependency)
    (by decide) (by decide) (by decide) (by decide)

theorem d6_ordinary (fork : CoveredFork s.benvStat.fork) :
    s.benvStat.rules.isPrecomp d6Dependency = false :=
  propext (iff_of_false (d6_not_precompile fork) (by decide))

theorem d6_image_keccak : Bytes.keccak WotsVerifierD6.code.data.toList =
    0xf3cdc181f1eec8eec7a5ae70f95d5a7ffa5cc950fa1b4958ebdc3d665f3a06c1 := by
  decide +kernel

/-- Built-in profile 3 pins the Keccak-256 hash of the verified WOTS D6
runtime. The kernel computes the hash of the 1,013 bytes. -/
theorem d6_pinned : ByteArray.keccak 0 WotsVerifierD6.code.size WotsVerifierD6.code =
    Nat.toB256 (builtinProfile 3).dependencyRuntime := by
  rw [ByteArray.keccak_eq_fips_of_le 0 _ _ (by omega), List.drop_zero,
    List.take_of_length_le (l := WotsVerifierD6.code.data.toList) (i := WotsVerifierD6.code.size)
      (Nat.le_of_eq (Array.length_toList (xs := WotsVerifierD6.code.data))),
    ← Bytes.keccak_eq_fips, d6_image_keccak]
  rfl

/-- The verified D6 runtime has the code hash that built-in profile 3 pins. -/
theorem d6_extHash (code : b.getCode d6Dependency = WotsVerifierD6.code) :
    extHash b d6Dependency = Nat.toB256 (builtinProfile 3).dependencyRuntime := by
  have nb : ¬ (b.getAcct d6Dependency).Empty := fun h => by
    have z : (b.getCode d6Dependency).size = 0 := h.1
    rw [code] at z
    exact absurd z (by decide +kernel)
  unfold extHash
  rw [ite_eq_right nb, code]
  exact d6_pinned

private theorem d6_selector {c : Sevm} {seed index digest : Nat} {proof : Bytes}
    (data : c.data = D6Profile.verifierInput seed index digest proof) :
    WotsEvm.cdWord c 0 >>> 224 = 0x1a926dff := by
  have sel : c.data.sliceD 0 4 0 = toU8 (be 4 0x1a926dff) := by
    have hs : (toU8 (be 4 0x1a926dff)).length = 4 := by rw [toU8_length,be_length]
    simp only [data,D6Profile.verifierInput,toU8_append,List.append_assoc,List.sliceD,List.drop_zero]
    rw [List.takeD_eq_take _ (by rw [List.length_append,hs]; omega),List.take_left' hs]
  have lt := Bytes.toNat_lt (c.data.sliceD (0+4) 28 0)
  rw [sliceD_length,show 256^28 = (2:Nat)^224 by decide] at lt
  rw [WotsEvm.cdWord,dataWord_eq,Nat.mod_eq_of_lt (by decide : 0 < 2^256),
    OwnerEvm.toNat_toB256',Nat.mod_eq_of_lt (cdw_lt ..),Nat.shiftRight_eq_div_pow]
  unfold cdw
  rw [List.sliceD_split _ _ 4 0 28,sel,toNat_append,sliceD_length,
    show 256^28 = (2:Nat)^224 by decide,Nat.mul_comm,Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt lt,Nat.add_zero]
  decide

/-- **`RootAnswer` from the WOTS verifier proofs.** With the verified runtime
at the pinned address, the verifier answers exactly the reference root on its
canonical input, at the fixed 3,000,000 stipend: `WotsEvm.succeeds` runs it
(its `Checked` input conditions follow from the canonical encoding, `Ready`
from the covered fork, its cost `49,843 + 261·height` fits the stipend), and
the run ends without an error. -/
theorem d6_root_answer {seed index digest root height : Nat} {proof : Bytes}
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (pinned : b.getCode d6Dependency = WotsVerifierD6.code)
    (seedBound : seed < 2^128) (indexBound : index < 2^64) (digestBound : digest < 2^256)
    (heightBound : height ≤ 64) (len : proof.length = 1176 + 24*height)
    (ok : Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest proof = .word root) :
    RootAnswer s b d6Dependency (D6Profile.verifierInput seed index digest proof) (Nat.toB256 root) := by
  have image : b.state.getCode d6Dependency = WotsVerifierD6.code := pinned
  refine ⟨depth, ?_, d6_ordinary fork, ?_⟩
  · have size : WotsVerifierD6.code.size ≠ 23 := by decide +kernel
    rw [image]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun h => size h.1)]
  intro msg frame _ gas
  let child := initSevm msg
  have covered : CoveredFork child.benvStat.fork := by
    change CoveredFork msg.benv.stat.fork
    rw [frame.rules]
    exact fork
  have code : child.code = WotsVerifierD6.code := frame.code.trans image
  obtain ⟨param,sd,idx,md,sig,short,off,sz⟩ :=
    D6Profile.verifier_decoded (s := child) seedBound indexBound digestBound (by omega) frame.data
  have span : 196 + proof.length ≤ child.data.length := by
    change 196 + proof.length ≤ msg.data.length
    rw [frame.data]
    simp only [D6Profile.verifierInput,List.length_append,toU8_length,be_length]
    omega
  have checks : WotsEvm.Checked child := by
    refine ⟨frame.value,d6_selector frame.data,by omega,by rw [param]; decide,
      by rw [WotsEvm.seedOf,sd]; exact seedBound,by rw [WotsEvm.kiOf,idx]; exact indexBound,
      by omega,by omega,by omega,by omega,by omega,by omega⟩
  have levels : WotsEvm.nLOf child = height := by rw [WotsEvm.nLOf,sz,len]; omega
  obtain ⟨post,w,⟨run⟩,_,result,out,_⟩ := WotsEvm.succeeds (sevm := child)
    (pre := initDevm msg) (g := msg.gas - (49843+261*height)) WotsEvm.Hk rfl code
    ⟨rfl,rfl⟩ short checks ⟨covered.rules_push0,covered.rules_shifts⟩
    (by change msg.gas = _; rw [levels]; omega)
  rw [param,sd,idx,md,sig,ok] at result
  cases result
  refine ⟨post,⟨run⟩,?_,out⟩
  exact Init.Member.error_eq (by decide +kernel) covered
    (lift_sound_noExec WotsVerifierD6.cert_check (sevm := child) code WotsEvm.noExec run)

/-- `m` bytes at offset `i` of the slice at `P`, read in place. -/
private theorem slice_take {xs : Bytes} {P n i m : Nat} (fits : i + m ≤ n) :
    xs.sliceD (P + i) m 0 = ((xs.sliceD P n 0).drop i).take m := by
  rw [← sliceD_sliceD' xs fits]
  unfold List.sliceD
  exact List.takeD_eq_take 0 (by rw [List.length_drop, List.takeD_length]; omega)

/-- `D6Verifies` from the facts a reference acceptance gives, read on the
calldata: the root word `R`, the seed word `S` and the chain bytes `B`. -/
private theorem d6_verifies_of {id key height digest index P n : Nat} {R S : B256} {B : Bytes}
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0) (builtin : builtinCode id = 3)
    (pinned : b.getCode d6Dependency = WotsVerifierD6.code) (digestBound : digest < 2^256)
    (lo : 0 < height) (hi : height ≤ 64) (idx : index < 2^height) (len : n = 1240 + 24*height)
    (rootW : Sevm.dataWord s (Nat.toB256 0 + Nat.toB256 P) = R)
    (seedW : Sevm.dataWord s (Nat.toB256 32 + Nat.toB256 P) = S)
    (body : s.data.sliceD (Nat.toB256 64 + Nat.toB256 P).toNat (height * 24 + 1176) 0 = B)
    (blen : B.length = height * 24 + 1176)
    (nz : R.toNat ≠ 0) (aligned : R.toNat % 2^64 = 0) (seedB : S.toNat < 2^128)
    (keyEq : key = D6Profile.keyOf R.toNat S.toNat)
    (computed : Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 S.toNat index digest B = .word R.toNat) :
    D6Verifies s b id key height digest index n (Nat.toB256 P) := by
  have idx64 : index < 2^64 := Nat.lt_of_lt_of_le idx (Nat.pow_le_pow_right (by decide) hi)
  have sm : S &&& Nat.toB256 340282366920938463463374607431768211455 = Nat.toB256 S.toNat := by
    rw [low128, Nat.mod_eq_of_lt seedB]
  have im : Nat.toB256 index &&& Nat.toB256 18446744073709551615 = Nat.toB256 index := by
    rw [low64, OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (by omega : index < 2^256), Nat.mod_eq_of_lt idx64]
  have input : d6Input s S (Nat.toB256 index) (Nat.toB256 digest) (Nat.toB256 P) (height * 24 + 1176) =
      D6Profile.verifierInput S.toNat index digest B := by
    unfold d6Input D6Profile.verifierInput
    rw [sm, im, body, blen]
    simp only [toBytes_toB256, toU8_append, List.append_assoc, pad]
  have root := d6_root_answer (b := b) fork depth pinned seedB idx64 digestBound hi (by omega) computed
  rw [toB256_toNat] at root
  refine ⟨builtin, ⟨lo, hi⟩, idx, by omega, d6_extHash pinned, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [seedW]
    exact seedB
  · rw [rootW]
    intro z
    apply nz
    rw [z, OwnerEvm.toNat_toB256', Nat.zero_mod]
  · rw [rootW]
    exact aligned
  · rw [rootW, seedW, sm, toBytes_toB256, ← toB256_toNat R, toBytes_toB256, ← toU8_append,
      ← toU8_append, kec_toU8, keyEq, D6Profile.keyOf, List.append_assoc]
  · rw [seedW, rootW, input]
    exact root

/-- **The built-in D6 check passes on a reference acceptance.** When the
reference D6 verifier (`d6Verify`, parameter word zero as for the built-in
profile) accepts the proof bytes at `P` for the key, digest, index and height,
and the verified runtime is at the pinned address, the owner's check of code
3 has every fact `verifyD6_fwd` needs, the verifier's answer included. -/
theorem d6_verifies {id key height digest index P n : Nat}
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0) (builtin : builtinCode id = 3)
    (pinned : b.getCode d6Dependency = WotsVerifierD6.code)
    (ptr : P < 2^128) (digestBound : digest < 2^256)
    (ok : d6Verify 0 key digest index height ((s.data.sliceD P n 0).map UInt8.toNat) = true) :
    D6Verifies s b id key height digest index n (Nat.toB256 P) := by
  simp only [d6Verify, toU8_map, decide_eq_true_eq] at ok
  obtain ⟨_, lo, hi, idx, len, nz, aligned, seedB, keyEq, computed⟩ := ok
  rw [sliceD_length] at len
  refine d6_verifies_of fork depth builtin pinned digestBound lo hi idx len ?_ ?_ ?_ ?_
    nz aligned seedB keyEq computed
  · unfold Sevm.dataWord
    rw [add_eq, OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (show 0 + P < 2^256 by omega), Nat.add_comm 0 P,
      slice_take (n := n) (i := 0) (m := 32) (by omega), List.drop_zero]
  · unfold Sevm.dataWord
    rw [add_eq, OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (show 32 + P < 2^256 by omega), Nat.add_comm 32 P,
      slice_take (n := n) (i := 32) (m := 32) (by omega)]
  · rw [add_eq, OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (show 64 + P < 2^256 by omega), Nat.add_comm 64 P,
      slice_take (n := n) (i := 64) (m := height * 24 + 1176) (by omega),
      List.take_of_length_le (l := (s.data.sliceD P n 0).drop 64) (i := height * 24 + 1176)
        (by rw [List.length_drop, sliceD_length]; omega)]
  · rw [List.length_drop, sliceD_length]
    omega

end Blanc.Lift.FlatSafeOwner.Live
