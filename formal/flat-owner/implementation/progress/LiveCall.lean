import FlatV.LiveBuiltin
import FlatV.PresenceCheck
import FlatV.RetireEncode
import FlatV.AbiPayload

/-! `Profiles.check` (entry 139) for a table profile: the proof length cap,
`present`, the argument encoder, then the adapter call with the fixed
3,000,000-gas stipend whose answer is one true word. The call's input is
`adapterInputAt` of the profile, the material, the digest, the one-time index,
the height and the proof bytes. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem Reaches.second_eq {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {d x y : B256}
    (h : x = y) (k : Reaches fs s (St b (d :: y :: S) M G) f P) :
    Reaches fs s (St b (d :: x :: S) M G) f P := h ▸ k

/-- The encoder's image for a profile at `p` and arguments at `p + 192 + 36`. -/
def argMemory (s : Sevm) (M : Mem) (q : Profile) (key : Nat) (digest : B256)
    (height p idx : Nat) (ptr len : B256) :=
  encodeArgs s M (Nat.toB256 (p+192+36)) (Nat.toB256 q.dependency) (Nat.toB256 q.parameters)
    (Nat.toB256 key) digest (Nat.toB256 idx) (Nat.toB256 height) ptr len

/-- The call input is `adapterInputAt`: the profile at `p`, the free pointer at
`p + 192` within 32 bits. -/
theorem argWire32 {p key idx height : Nat} {digest ptr len : B256} {q : Profile}
    (hi : p+192 ≤ 2^32) (size : p+192 ≤ M.size) (aligned : M.size%32=0)
    (space : Room M (p+192) abiSpace)
    (fields : ProfileAt M p q) (cap : len.toNat ≤ 32768) (index : idx < 2^64) (depth : height < 2^8) :
    wire (argMemory s M q key digest height p idx ptr len) (endOfArgs (Nat.toB256 (p+192+36)) len) =
      adapterInputAt q key digest.toNat idx height (s.data.sliceD ptr.toNat len.toNat 0) := by
  have low := fields.lo
  have d : (Nat.toB256 p + Nat.toB256 64).toNat = p+64 := by onorm
  have c : (Nat.toB256 p + Nat.toB256 128).toNat = p+128 := by onorm
  have ra : (adapterAt M (Nat.toB256 p)).2 = M := by
    unfold adapterAt
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by onorm; omega))
  have rd : (depAt M (Nat.toB256 p)).2 = M := by
    unfold depAt; rw [ra]
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by rw [d]; omega))
  have rp : (paramsAt M (Nat.toB256 p)).2 = M := by
    unfold paramsAt; rw [rd]
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by rw [c]; omega))
  have rf : (M.read 64 32).2 = M := Mem.read_snd_eq_self (memExtSize_of_le aligned (by omega))
  have de : (depAt M (Nat.toB256 p)).1.toB256 = Nat.toB256 q.dependency := by
    unfold depAt; rw [ra,d]; exact fields.dependency
  have pa : (paramsAt M (Nat.toB256 p)).1.toB256 = Nat.toB256 q.parameters := by
    unfold paramsAt; rw [rd,c]; exact fields.parameters
  have h := payload_bytes (s := s) (ptr := ptr) (idx := idx) (key := key) (digest := digest)
    space cap de pa fields.dependencyBound index depth
  simp only [payload,rp,rf,space.free,de,pa,add_eq,Nat.add_comm 36 (p+192)] at h
  exact h

/-- `Profiles.check` for a table profile at `p` whose adapter and dependency are
present and whose adapter answers one true word on `adapterInputAt`. -/
theorem check_fwd {n p f L kN iN hN : Nat} {ptr dg : B256} {q : Profile}
    (fork : CoveredFork s.benvStat.fork)
    (at_ : ProfileAt M p q) (hfp : f = p + 192) (pres : ProfilePresent b q)
    (ok : Accepts s b (Nat.toB256 q.adapter).toAdr
      (adapterInputAt q kN dg.toNat iN hN (s.data.sliceD ptr.toNat n 0)))
    (hn : n ≤ 32768) (hi : iN < 2^64) (hh : hN < 2^8)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + abiSpace ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3130000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 n :: ptr :: Nat.toB256 hN :: Nat.toB256 iN :: dg :: Nat.toB256 kN ::
      Nat.toB256 p :: tag :: S) M G) t_2f7b_c139 (RetW L 3030000 M S G 1) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have lo : 128 ≤ p := at_.lo
  unfold abiSpace at hf
  unfold t_2f7b_c139
  fpay 38
  fwalk 7
  refine Reaches.branchTo_cases (g := t_2f92_c61) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    apply h
    onorm; simp; omega
  try unfold t_2f87_c139
  fpay 29
  fwalk 4
  refine Reaches.callRet (j := 194) (g := t_3464_c194) rfl
    (present194_fwd (L := M.size) fork rfl (by omega) wf fp al (by omega) (by omega) (by slen) (by omega))
    Scr1.ret fun D r run => ?_
  obtain ⟨a1, x1, m1, g1, e1, sz1, sc1, hg1⟩ := r
  cases e1
  obtain ⟨a1', m1', g1', st1, _, eq1⟩ := presentRun fork wf at_ run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sa1 : a1.state = b.state := (St.state_inj eq1).trans st1
  rw [ite_eq_left pres] at hx1
  subst hx1
  have at1 := at_.scratch sc1
  have wf1 := sc1.wf
  have fp1 : mword m1 64 = Nat.toB256 f := (sc1.same 64 (by omega)).trans fp
  have cm1 : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have al1 : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM1 : m1.size ≤ L := by rw [sz1]; exact hM
  have fin1 : f ≤ m1.size := by rw [sz1]; exact fin
  clear wf fp al hM
  have wf := wf1
  have fp := fp1
  have al := al1
  have hM := hM1
  try unfold t_2f90_c139
  fpay 31
  fwalk 2
  try unfold t_2f92_c61
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_2f9e_c61
  fpay 117
  fwalk 2
  rd (p)
  rw [at1.adapter]
  fwalk 4
  rd (p + 64)
  rw [at1.dependency]
  fwalk 3
  rd (p + 128)
  rw [at1.parameters]
  fwalk 1
  rdfp
  fwalk 20
  refine Reaches.second_eq (y := Nat.toB256 (f + 36)) (by wv) ?_
  refine Reaches.callRet (j := 153) (g := t_4b5c_c153) rfl
    (args_fwd (q := f + 36) fork rfl hn hLb wf fp al hL hM (by omega) (by omega) (by omega) (by omega)
      (by slen) (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, top2, fp2, af2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := encoded run
  have hm2 := St.memory_inj eq2
  have hs2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sa1
  have cm2 := calc_mono af2.cap
  have room2 : Room m2 f abiSpace := ⟨af2.wf, fp2, by omega, by unfold abiSpace; omega⟩
  have inside : x2.toNat ≤ m2.size := by rw [hx2]; onorm; omega
  have wire2 : wire m2 x2 = adapterInputAt q kN dg.toNat iN hN (s.data.sliceD ptr.toNat n 0) := by
    rw [hm2, hs2]
    subst hfp
    have w := argWire32 (s := s) (M := m1) (key := kN) (digest := dg) (idx := iN) (height := hN) (ptr := ptr)
      (len := Nat.toB256 n) (by omega) fin1 al ⟨wf, fp, by omega, by unfold abiSpace; omega⟩
      at1 (by onorm; omega) hi hh
    simp only [toNat_toB256', Nat.mod_eq_of_lt (show n < 2^256 by omega)] at w
    exact w
  have ok2 : Accepts s b2 (Nat.toB256 q.adapter).toAdr (wire m2 x2) := by
    rw [wire2]; exact ok.same sb2
  obtain ⟨G', rfl⟩ : ∃ G', g2 = G' + 107 := ⟨g2 - 107, by omega⟩
  refine prepare fork (by omega) room2 af2.al inside (by onorm; omega) hs2 (by slen) ?_
  intro m3 n3 sz3 wf3 fp3 big3 win3 bytes3
  obtain ⟨u, m4, g4, hg4, _, sz4, wf4, fp4, run4⟩ := answer (i := f + 32) (S := S) (G := G') fork wf3 (by rw [sz3]; exact af2.al)
    (by omega) (by omega) (by rw [sz3]; omega) bytes3 ok2 (by slen) (by omega)
  have e4 : (mword m4 64).toNat = x2.toNat := by rw [fp4, fp3]
  have lo4 : f + 292 ≤ x2.toNat := by
    rw [hs2]
    exact (endOfArgs_num (f := f) (len := Nat.toB256 n) (by omega) (by onorm; omega)).1
  exact ⟨_, ⟨u, m4, g4, rfl, ⟨wf4, by rw [sz4, sz3]; exact af2.al, by have := af2.grow; omega,
    by rw [e4]; omega, by rw [e4, sz4, sz3]; exact inside, by rw [sz4, sz3]; exact af2.cap⟩,
    by rw [sz4, sz3]; omega⟩, run4⟩

end Blanc.Lift.FlatSafeOwner.Live
