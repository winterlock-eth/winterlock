import FlatV.LiveCall
import FlatV.LiveVerifyWalk
import FlatV.LiveD6

/-! `_verify` (entry 122) for a configured table profile: the key's profile is
admitted and not retired, its built-in code is 0, the table profile is loaded
into a fresh six-word allocation, and `Profiles.check` (entry 139) returns
true. Walk drafted by the live helper (tmp/live/LiveVerify.table.lean.txt).
`VerifyWalk.table` is the configured-profile instance of `VerifyWalk`, and
`VerifyWalk.d6` the instance for the built-in WOTS D6 (code 3, the build helper's
`verifyD6_fwd`). -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem Reaches.nameDevm {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {S : List B256}
    (k : ∀ u : Devm, u = b → Reaches fs s (St u S M G) f P) : Reaches fs s (St b S M G) f P := k b rfl

/-- `_verify` for a key at `y` whose profile `id` is a table profile, admitted and
not retired, present, and whose adapter answers one true word on `adapterInputAt`. -/
theorem verifyTable_fwd {y id kN hN n iN dgN f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 id) (hkN : mword M (y + 32) = Nat.toB256 kN)
    (hhN : mword M (y + 128) = Nat.toB256 hN)
    (gate : Gate s b id) (code0 : builtinCode id = 0)
    (pres : ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot id 4)))
    (ok : Accepts s b (Nat.toB256 (tableAt (sto b s.currentTarget) (mapSlot id 4)).adapter).toAdr
      (adapterInputAt (tableAt (sto b s.currentTarget) (mapSlot id 4)) kN dgN iN hN
        (s.data.sliceD ptr.toNat n 0)))
    (hidl : id < 2^256) (hn : n ≤ 32768) (hi : iN < 2^64) (hh : hN < 2^8)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 + abiSpace ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 20)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 n :: ptr :: Nat.toB256 iN :: Nat.toB256 dgN :: Nat.toB256 y :: tag :: S) M G)
      t_172d_c122 (Ret0 L 3060000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  have hf' := hf
  unfold abiSpace at hf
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
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sa1 : a1.state = b.state := (St.state_inj eq1).trans st1
  rw [ite_eq_left gate.admitted] at hx1
  subst hx1
  have k1 : mword m1 (y + 32) = Nat.toB256 kN := (sc1.same _ (by omega)).trans hkN
  have h1 : mword m1 (y + 128) = Nat.toB256 hN := (sc1.same _ (by omega)).trans hhN
  have fp1 : mword m1 64 = Nat.toB256 f := (sc1.same 64 (by omega)).trans fp
  have wf1 := sc1.wf
  have cm1 : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have al1 : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM1 : m1.size ≤ L := by rw [sz1]; exact hM
  have fin1 : f ≤ m1.size := by rw [sz1]; exact fin
  have grow0 : M.size ≤ m1.size := by rw [sz1]
  clear hkN hhN fp al hM fin
  have hcm1 := calc_mono hM1
  rename_i wf0
  have wf := wf1
  have fp := fp1
  have al := al1
  have hM := hM1
  try unfold t_1738_c122
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_175d_c30) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    revert h
    decide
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
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sa2 := St.state_inj eq2
  rw [Nat.mod_eq_of_lt hidl, code0] at hx2
  subst hx2
  try unfold t_179e_c30
  fpay 45
  fwalk 10
  refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    revert h
    decide
  try unfold t_17ac_c30
  fpay 48
  fwalk 4
  rd (y + 32)
  rw [k1]
  fwalk 4
  rd (y + 128)
  rw [h1]
  fwalk 3
  wr (0)
  have u0 := vk
  fpay 19
  fwalk 3
  wr (32)
  carry u0 0
  have u32 : mword Mw 32 = Nat.toB256 4 := vk.trans (by wv)
  fpay 82
  fwalk 4
  kc (0) 64 42
  rw [kec_words u0 u32]
  fwalk 1
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 13
  fwalk 1
  sl
  fpay 25
  fwalk 5
  wr (f)
  have w0 := vk
  fpay 19
  fwalk 3
  sl
  fpay 28
  fwalk 6
  wr (f + 32)
  have w1 := vk
  carry w0 f
  fpay 19
  fwalk 3
  sl
  fpay 37
  fwalk 9
  wr (f + 64)
  have w2 := vk
  carry w0 f
  carry w1 (f + 32)
  fpay 19
  fwalk 3
  sl
  fpay 19
  fwalk 3
  wr (f + 96)
  have w3 := vk
  carry w0 f
  carry w1 (f + 32)
  carry w2 (f + 64)
  fpay 16
  fwalk 2
  sl
  fpay 28
  fwalk 6
  wr (f + 128)
  have w4 := vk
  carry w0 f
  carry w1 (f + 32)
  carry w2 (f + 64)
  carry w3 (f + 96)
  fpay 22
  fwalk 4
  sl
  fpay 31
  fwalk 7
  wr (f + 160)
  have w5 := vk
  carry w0 f
  carry w1 (f + 32)
  carry w2 (f + 64)
  carry w3 (f + 96)
  carry w4 (f + 128)
  simp only [storv, sto_afterSload, sto_state sa2, sto_state sa1] at w0 w1 w2 w3 w4 w5
  have skm (x : Nat) : sto b s.currentTarget
      (x % 115792089237316195423570985008687907853269984665640564039457584007913129639936) =
      sto b s.currentTarget x := by
    rw [show (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat) =
      2^256 by norm_num]
    exact sto_key_mod _ _ x
  onorm at w0 w1 w2 w3 w4 w5
  simp only [skm, mask160, mask8] at w0 w1 w2 w3 w4 w5
  -- the six words form the table profile at `f`
  have at_ : ProfileAt Mw f (tableAt (sto b s.currentTarget) (mapSlot id 4)) := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    · rw [w0]
      simp only [tableAt]
    · rw [w1]
      simp only [tableAt]
    · rw [w2]
      simp only [tableAt]
    · rw [w3]
      simp only [tableAt]
    · rw [w4]
      simp only [tableAt]
    · rw [w5]
      have m : sto b s.currentTarget (mapSlot id 4 + 5) % 256 %
          115792089237316195423570985008687907853269984665640564039457584007913129639936 =
          sto b s.currentTarget (mapSlot id 4 + 5) % 256 := Nat.mod_eq_of_lt (by omega)
      simp only [tableAt, m]
      by_cases h : sto b s.currentTarget (mapSlot id 4 + 5) % 256 = 0 <;> simp [h]
  have ok' : Accepts s b (Nat.toB256 (tableAt (sto b s.currentTarget) (mapSlot id 4)).adapter).toAdr
      (adapterInputAt (tableAt (sto b s.currentTarget) (mapSlot id 4)) kN (Nat.toB256 dgN).toNat iN hN
        (s.data.sliceD ptr.toNat n 0)) := by
    unfold adapterInputAt at ok ⊢
    rw [toNat_toB256', show (2:Nat)^256 = 256^32 by norm_num, be_mod]
    exact ok
  refine Reaches.nameDevm fun u hu => ?_
  have su : u.state = b.state := by
    rw [hu]
    simp only [loadState]
    exact sa2.trans ((loadState _ _ _).trans sa1)
  simp only [List.set]
  fpay 50
  fwalk 11
  simp only [List.set]
  refine Reaches.callRet (j := 139) (g := t_2f7b_c139) rfl
    (check_fwd (n := n) (p := f) (f := f + 192) (L := L) (kN := kN) (iN := iN) (hN := hN) fork at_ rfl
      ((ProfilePresent.state su _).mpr pres) (ok'.same su) hn hi hh hLb wf fp al hL hM (by unfold abiSpace; omega)
      (by omega) ?room ?gas) RetW.ret fun D r _ => ?_
  case room => slen
  case gas => omega
  obtain ⟨a3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  have cm3 := calc_mono af3.cap
  have gr3 := af3.grow
  try unfold t_183a_c30
  fpay 20
  fwalk 2
  refine Reaches.jump (show prog[140]? = some t_1856_c140 from rfl) ?_
  try unfold t_1856_c140
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_188f_c140
  fpay 35
  fwalk 9
  exact Reaches.ret ⟨_, _, _, rfl, ⟨af3.wf, af3.al, by omega, af3.lo, af3.fin, af3.cap⟩, by omega⟩

theorem Plain.nonempty {x : Adr} (p : Plain b x) : (b.getCode x).toList ≠ [] := by
  intro h
  apply p.1
  rw [ByteArray.size_eq_length_toList, h]
  rfl

theorem Plain.preserved {a : Devm} {x : Adr} (p : Plain b x) (pr : Preserves b a) : Plain a x := by
  unfold Plain
  rw [pr.code x (Plain.nonempty p)]
  exact p

/-- A present profile stays present in every state with the same nonempty code. -/
theorem ProfilePresent.preserved {a : Devm} {q : Flat.Storage.Profile} (h : ProfilePresent b q) (pr : Preserves b a) :
    ProfilePresent a q := by
  obtain ⟨p, e, d⟩ := h
  refine ⟨Plain.preserved p pr, (extHash_kept (Plain.nonempty p) (pr.code _ (Plain.nonempty p))).trans e, ?_⟩
  rcases d with d | ⟨n, dp, de⟩
  · exact Or.inl d
  · exact Or.inr ⟨n, Plain.preserved dp pr,
      (extHash_kept (Plain.nonempty dp) (pr.code _ (Plain.nonempty dp))).trans de⟩

/-- A configured table profile (built-in code 0): the profile is present, the index
is below `2^64`, the height below `2^8`, the proof at most 32,768 bytes, and the
adapter answers one true word on `adapterInputAt`. -/
theorem VerifyWalk.table {id kN hN dgN iN n : Nat} {ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (gate : Gate s b id) (code0 : builtinCode id = 0) (hid : id < 2^256)
    (hn : n ≤ 32768) (hi : iN < 2^64) (hh : hN < 2^8)
    (pres : ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot id 4)))
    (ok : Accepts s b (Nat.toB256 (tableAt (sto b s.currentTarget) (mapSlot id 4)).adapter).toAdr
      (adapterInputAt (tableAt (sto b s.currentTarget) (mapSlot id 4)) kN dgN iN hN
        (s.data.sliceD ptr.toNat n 0))) :
    VerifyWalk s b id kN hN dgN iN ptr (Nat.toB256 n) := by
  intro a M S G y f L tag pr hy hyf hk hm hhN hLb wf fp al hL hM hf fin room gas
  have e : sto a = sto b := funext fun x => funext (sto_of_stor pr.stor x)
  have pres' := ProfilePresent.preserved pres pr
  have ok' := ok.preserved (Plain.nonempty pres.1) pr
  rw [← e] at pres' ok'
  unfold verifyRoom at hf
  exact verifyTable_fwd fork hy hyf hk hm hhN (Gate.preserved gate pr) code0 pres' ok' hid hn hi hh hLb wf fp al
    hL hM (by omega) fin room gas

/-- Built-in code 3 (WOTS D6): the facts of `D6Verifies` (height 1 to 64, the
index below `2^height`, a `1240 + 24·height`-byte proof, the pinned verifier's
hash and its answer, the committed root). -/
theorem VerifyWalk.d6 {id kN hN dgN iN n : Nat} {ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (gate : Gate s b id) (hid : id < 2^256) (v : D6Verifies s b id kN hN dgN iN n ptr) :
    VerifyWalk s b id kN hN dgN iN ptr (Nat.toB256 n) := by
  intro a M S G y f L tag pr hy hyf hk hm hhN hLb wf fp al hL hM hf fin room gas
  unfold verifyRoom abiSpace at hf
  exact verifyD6_fwd fork hy hyf hk hm hhN (Gate.preserved gate pr) (v.preserved pr) hid hLb wf fp al hL hM
    (by omega) fin (by omega) gas

end Blanc.Lift.FlatSafeOwner.Live
