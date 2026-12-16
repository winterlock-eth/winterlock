import FlatV.InitGenesis
import FlatV.InitProfile
import FlatV.InitCheck

/-! `FlatOwner._announce(Profiles.leanSphincsF(), material)` in the
constructor: the profile checks, the one storage write and the four events. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps extHash hash_step read128)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

/-- A set flag at the joins of the `||` chain reaches `revert InvalidKey()`. -/
theorem join3 {v : B256} {r : Seg} (set : v ≠ 0)
    (p : SFunc.RunCut prog s [] (St b (v :: S) M G) t_01fa_c3 r) (ok : r = .done (.returned d)) : False := by
  subst ok
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨hc,_,p⟩
  · exact SFunc.RunCutP.false_of_noOk p (by decide)
  · exact set (eqCheck_ne_zero hc)

theorem join2 {v : B256} {r : Seg} (set : v ≠ 0)
    (p : SFunc.RunCut prog s [] (St b (v :: S) M G) t_01f1_c2 r) (ok : r = .done (.returned d)) : False := by
  ow at p
  obrto p with hc
  · exact set hc
  · exact join3 set p ok

theorem join1 {v : B256} {r : Seg} (set : v ≠ 0)
    (p : SFunc.RunCut prog s [] (St b (v :: S) M G) t_01df_c1 r) (ok : r = .done (.returned d)) : False := by
  ow at p
  obrto p with hc
  · exact set hc
  · exact join2 set p ok

/-- The value `_created = uint64(block.timestamp)` stores into an empty slot 0. -/
theorem slotWord (t : B256) :
    ((Nat.toB256 115792089237316195423570985008687907853269984665640564039476030751986839191551 &&& t) *
        Nat.toB256 18446744073709551616 |||
      ~~~Nat.toB256 115792089237316195423570985008687907853610267032561502502902511871271188299776 &&&
        Nat.toB256 0) = Nat.toB256 (t.toNat % 2^64 * 2^64) := by
  rw [← toB256_toNat t]
  onorm
  apply B256.toNat_inj
  simp only [B256.toNat_or,B256.toNat_and,toNat_toB256',Nat.zero_mod,Nat.and_zero,Nat.or_zero]
  rw [Nat.and_comm,show (18446744073709551615 : Nat) = 2^64 - 1 from rfl,and_low_mask]
  rfl

/-- Event signatures (`keccak256` of the declarations in FlatOwner.sol). -/
def resetTopic : Nat := 0xd7dbb31a1df452c1fdd44be0ec191629e7a6085e517f6752003b02e3be28d639
def configuredTopic : Nat := 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7
def installedTopic : Nat := 0x8307d5eb0a0c1bf370ebd46de58967623e068a3d5defa9c96b987f3c425d5485
def writtenTopic : Nat := 0x5f8773c792bf5a134cb253293bd454bb4757afea3728aa474a9648be0ebe0f11

/-- The four bootstrap events, in order: `Reset(1, planHash)`,
`Configured(LEAN_SPHINCS_F, true)`, `Installed(stamp, 0, context,
fact(Bootstrap, LEAN_SPHINCS_F), 0, block.timestamp)` and
`Written(0, stamp, _root(plan))`. -/
def announceLogs (s : Sevm) (pk : Nat) : List Log :=
  [⟨s.currentTarget, [Nat.toB256 resetTopic, Nat.toB256 1,
      Nat.toB256 (planWord 1 0 Flat.Storage.lsfId pk)], []⟩,
   ⟨s.currentTarget, [Nat.toB256 configuredTopic, Nat.toB256 Flat.Storage.lsfId], toU8 (be 32 1)⟩,
   ⟨s.currentTarget, [Nat.toB256 installedTopic, Nat.toB256 (stampWord s pk), Nat.toB256 0],
      toU8 (be 32 (contextWord s pk) ++ be 32 (factHash 0 Flat.Storage.lsfId) ++ be 32 0 ++
        be 32 s.benvStat.time.toNat)⟩,
   ⟨s.currentTarget, [Nat.toB256 writtenTopic, Nat.toB256 0, Nat.toB256 (stampWord s pk)],
      toU8 (rootBytes Flat.Storage.lsfId pk)⟩]

theorem sto_state {c b : Devm} (h : c.state = b.state) : sto c = sto b := by
  funext a k
  simp only [sto,Devm.getStorVal,Devm.getAcct,h]

/-- `_announce(Profiles.leanSphincsF(), material)` on an empty slot 0: the
key is nonzero, the verifier's code hash is pinned, slot 0 receives the
creation time and nothing else is written, and exactly the four bootstrap
events are emitted. -/
theorem announce (fork : CoveredFork s.benvStat.fork) (code : Constant s) {pk : Nat} {impl : B256}
    (first : First M) (zero : sto b s.currentTarget 0 = 0)
    (run : SFunc.Run prog s (St b [Nat.toB256 pk, Nat.toB256 384, Nat.toB256 0x14f, Nat.toB256 pk, impl] M G)
      t_01b6_c19 (.returned d)) :
    Nat.toB256 pk ≠ 0 ∧ extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash ∧
      stampWord s pk ≠ 0 ∧ ∃ c m gas, d = St c [Nat.toB256 pk, impl] m gas ∧ Room m 3616 200 ∧
      (∀ k, sto c s.currentTarget k =
        if k % 2^256 = 0 then s.benvStat.time.toNat % 2^64 * 2^64 else sto b s.currentTarget k) ∧
      c.logs = b.logs ++ announceLogs s pk := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,ad,rt,dep,drt,par,one⟩ := first
  have p := run.cut
  ow at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 25) (by decide) rfl p
  obtain ⟨x,m1,_,rfl,⟨wf1,fp1,_,_⟩,k1⟩ := profileId (n := 3840) ⟨wf,fp,by omega,by omega⟩ call
  ow at p
  obtain ⟨_,copy,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_codecopy copy
  ow at p
  onorm at p
  rw [code] at p
  settle p
  obrto p with hc
  swap
  · exact (join1 hc p rfl).elim
  obtain rfl : x = Nat.toB256 Flat.Storage.lsfId := eqCheck_ne_zero (eqCheck_eq_zero hc)
  have one1 := k1 544 (by omega) (by omega)
  have dep1 := k1 448 (by omega) (by omega)
  have drt1 := k1 480 (by omega) (by omega)
  rw [one] at one1
  rw [dep] at dep1
  rw [drt] at drt1
  unfold mword at one1
  ow at p
  settle p
  simp only [one1] at p
  settle p
  obrto p with hc
  swap
  · exact absurd hc (by decide)
  ow at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 13) (by decide) rfl p
  unfold mword at dep1 drt1
  obtain ⟨c1,w,m2,_,rfl,st1,lg1,wf2,same2,pres⟩ := present (by mem_disch)
    (by unfold mword; mem_simp; rw [dep1]; rfl) (by unfold mword; mem_simp; rw [drt1]; rfl) call
  ow at p
  obrto p with hc
  swap
  · exact (join3 hc p rfl).elim
  have found := pres (fun h => by rw [h] at hc; exact absurd hc (by decide))
  ow at p
  rcases ric_branch p with ⟨hc,_,p⟩ | ⟨nz,_,p⟩
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 14) (by decide) rfl p
  obtain ⟨_,rfl⟩ := keep call
  ow at p
  settle p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_timestamp step
  have fp2 : (m2.read 64 32).1.toB256 = Nat.toB256 832 := by
    have e := same2 64
    unfold mword at e
    rw [e]
    mem_simp
    exact fp1
  ow at p
  settle p
  simp only [fp2] at p
  settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 15) (by decide) rfl p
  obtain ⟨nzs,m3,_,rfl,⟨wf3,fp3,_,_⟩,k3⟩ := genesis (f := 960) (n := 1024) fork code
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ call
  have pr3 := k3 896 (by omega) (by omega)
  have ma3 := k3 928 (by omega) (by omega)
  unfold mword at pr3 ma3
  mem_simp at pr3 ma3
  simp only [Nat.reduceAdd] at fp3
  ow at p
  settle p
  iterate 3 (try simp only [fp3,pr3] at p); settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 16) (by decide) rfl p
  obtain ⟨nzf,m4,_,rfl,⟨wf4,fp4,_,_⟩,k4⟩ := fact (f := 3104) (n := 512)
    ⟨by mem_disch,by mem_simp; exact fp3,by omega,by omega⟩ call
  have pr4 := k4 896 (by omega) (by omega)
  have ma4 := k4 928 (by omega) (by omega)
  unfold mword at pr4 ma4
  mem_simp at pr4 ma4
  rw [pr3] at pr4
  rw [ma3] at ma4
  simp only [Nat.reduceAdd] at fp4
  ow at p
  settle p
  iterate 3 (try simp only [fp4,pr4,ma4] at p); settle p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_timestamp step
  ow at p
  settle p
  iterate 3 (try simp only [fp4,pr4,ma4] at p); settle p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  settle p
  iterate 3 (try simp only [fp4,pr4,ma4] at p); settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 24) (by decide) rfl p
  obtain ⟨m5,_,rfl,wf5,below5,enc5⟩ := keyEncode (pos := 3616) (key := 3424)
    (profile := Flat.Storage.lsfId) (material := pk) (by mem_disch) (by omega) (by omega)
    (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
    (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp) call
  have fp5 := below5 64 (by omega)
  unfold mword at fp5
  mem_simp at fp5
  ow at p
  settle p
  iterate 3 (try simp only [fp5] at p); settle p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have same := sto_state st1
  have z0 : sto c1 s.currentTarget 0 = 0 := by rw [same]; exact zero
  refine ⟨eqCheck_eq_zero (eqCheck_ne_zero nz),found,nzs,_,_,_,rfl,
    ⟨by mem_disch,by mem_simp; rw [fp5],by omega,by omega⟩,?_,?_⟩
  · intro k
    simp only [sto_addLog]
    rw [z0,slotWord,sto_afterSstore,sto_afterSload,same]
    have small : s.benvStat.time.toNat % 2^64 * 2^64 < 2^256 := by
      have := Nat.mod_lt s.benvStat.time.toNat (show 0 < 2^64 by decide)
      calc _ < 2^64 * 2^64 := Nat.mul_lt_mul_of_pos_right this (by decide)
        _ = 2^128 := by decide
        _ < 2^256 := by decide
    rw [Nat.zero_mod,Nat.mod_eq_of_lt small]
  · have d1 : (m3.read 3104 0).1 = [] := rfl
    rw [read_192] at enc5
    simp only [Nat.reduceAdd] at enc5
    simp only [Devm.addLog_logs,afterSstore_logs,afterSload_logs,lg1,d1,enc5,read128]
    mem_simp
    simp only [toBytes_eq s.benvStat.time,announceLogs,rootBytes,toU8_append,List.append_assoc,
      List.singleton_append,List.cons_append,List.nil_append]
    have sl : List.sliceD (toU8 (be 32 s.benvStat.time.toNat)) 0 32 0 = toU8 (be 32 s.benvStat.time.toNat) := by
      first
        | exact Blanc.sliceD_self _ (by simp only [toU8_length,be_length])
        | exact Bytes.sliceD_zero_length (by simp only [toU8_length,be_length])
    rw [sl]
    rfl

end Blanc.Lift.Init.Member
