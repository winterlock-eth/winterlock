import FlatV.LiveBuiltin
import FlatV.RetireVerify

/-! `_verify` (entry 122) for a key whose profile is the built-in
leanSPHINCS-f (code 1, every member's starting profile): the profile is
admitted and not retired, `Profiles.builtin` gives code 1, and
`Profiles.checkBuiltin` (entry 141) returns true. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem storv {d : Devm} {a : Adr} (x : B256) : d.getStorVal a x = Nat.toB256 (sto d a x.toNat) := by
  rw [← getStorVal_eq_sto, toB256_toNat]

theorem sto_key_mod (d : Devm) (a : Adr) (k : Nat) : sto d a (k % 2^256) = sto d a k := by
  unfold sto; rw [toB256_mod]

/-- The slot hash of two scratch words. -/
theorem kec_words {m : Mem} {x y : Nat} (h0 : mword m 0 = Nat.toB256 x) (h32 : mword m 32 = Nat.toB256 y) :
    Bytes.keccak (m.read 0 64).1 = Nat.toB256 (mapSlot x y) := by
  rw [keccak_eq, read_words2]
  simp only [Nat.zero_add] at h32 ⊢
  rw [h0, h32, toBytes_toB256, toBytes_toB256, ← toU8_append, kec_toU8]
  rfl

/-- `_verify` for a key at `y` whose profile `id` is the built-in leanSPHINCS-f,
admitted and not retired, with height 0, a one-time index 0 and a 4,660-byte
proof: the pinned verifier has its pinned code hash and answers one true word on
`key || digest || proof`. -/
theorem verify_fwd {y id kN dgN f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 id) (hkN : mword M (y + 32) = Nat.toB256 kN)
    (hhN : mword M (y + 128) = Nat.toB256 0)
    (gate : Gate s b id) (code1 : builtinCode id = 1)
    (hash : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 kN).toBytes ++ ((Nat.toB256 dgN).toBytes ++ s.data.sliceD ptr.toNat 4660 0)))
    (hidl : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 20)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 4660 :: ptr :: Nat.toB256 0 :: Nat.toB256 dgN :: Nat.toB256 y ::
      tag :: S) M G) t_172d_c122 (Ret0 L 3060000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_172d_c122
  fpay 34
  fwalk 2
  rd (y)
  rw [hid]
  fwalk 3
  refine Reaches.callRet (j := 164) (g := t_1899_c164) rfl
    (admitted_fwd (L := M.size) fork rfl wf fp al (by omega) (by slen) (by omega)) Scr1.ret fun D r run => ?_
  obtain ⟨a1, x1, m1, g1, e1, sz1, sc1, hg1⟩ := r
  cases e1
  obtain ⟨a1', m1', g1', st1, _, eq1⟩ := admittedRun fork hidl wf run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sa1 : a1.state = b.state := (St.state_inj eq1).trans st1
  rw [if_pos gate.admitted] at hx1
  subst hx1
  have k1 : mword m1 (y + 32) = Nat.toB256 kN := (sc1.same _ (by omega)).trans hkN
  have h1 : mword m1 (y + 128) = Nat.toB256 0 := (sc1.same _ (by omega)).trans hhN
  have fp1 : mword m1 64 = Nat.toB256 f := (sc1.same 64 (by omega)).trans fp
  have wf1 := sc1.wf
  have cm1 : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have al1 : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM1 : m1.size ≤ L := by rw [sz1]; exact hM
  have fin1 : f ≤ m1.size := by rw [sz1]; exact fin
  have wf := wf1
  have fp := fp1
  have al := al1
  have hM := hM1
  have hcm := calc_mono hM
  try unfold t_1738_c122
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_175d_c30) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    revert h
    first | decide | (onorm; simp)
  try unfold t_173f_c122
  fpay 20
  fwalk 4
  wr (0)
  have v0 := vk
  carry k1 (y + 32)
  carry h1 (y + 128)
  fpay 16
  fwalk 2
  wr (32)
  carry v0 0
  carry k1 (y + 32)
  carry h1 (y + 128)
  have v32 : mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 58
  fwalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  sl
  rw [getStorVal_eq_sto, sto_state sa1]
  fpay 44
  fwalk 5
  try unfold t_175d_c30
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · have u := gate.unretired
    exfalso
    onorm at h
    simp only [mask8] at h
    omega
  try unfold t_1794_c30
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega))
    Leaf1.ret fun D r run => ?_
  obtain ⟨a2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := builtinRun run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sa2 := St.state_inj eq2
  rw [Nat.mod_eq_of_lt hidl, code1] at hx2
  subst hx2
  try unfold t_179e_c30
  fpay 45
  fwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    first | decide | (onorm; simp)
  try unfold t_183f_c30
  fpay 64
  fwalk 6
  rd (y + 32)
  rw [k1]
  fwalk 5
  rd (y + 128)
  rw [h1]
  fwalk 3
  have sa21 : a2.state = b.state := sa2.trans ((loadState _ _ _).trans sa1)
  have ok2 := ok.same sa21
  have hash2 : extHash a2 (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime := (extHash_state sa21 _).trans hash
  refine Reaches.callRet (j := 141) (g := t_306b_c141) rfl
    (builtin141_fwd fork hash2 ok2 hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) RetW.ret fun D r _ => ?_
  obtain ⟨a3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  have cm3 := calc_mono af3.cap
  have gr3 := af3.grow
  have wf := af3.wf
  have al := af3.al
  have hM := af3.cap
  try unfold t_1856_c30
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    first | decide | (onorm; simp)
  try unfold t_188f_c30
  fpay 35
  fwalk 9
  exact Reaches.ret ⟨_, _, _, rfl, ⟨af3.wf, af3.al, by omega, af3.lo, af3.fin, af3.cap⟩, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
