import FlatV.VoteSlice
import FlatV.LiveD6
import FlatV.SignIndexArithmetic

/-! The two built-in key paths `_vote` covers, and `_verify` (122) for either:
the leanSPHINCS-f key (code 1) at height 0 with index 0 and a 4,660-byte proof
([LiveVerify](../progress/LiveVerify.lean)), or the one-time WOTS D6 key
(code 3) at height 1 to 64 ([LiveD6](../progress/LiveD6.lean)). Also the
8-bit decrement (entry 150) that `_vote` uses for `height - 1`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The key paths of a vote, on the state `b` the row is read in: the
built-in leanSPHINCS-f (code 1) at height 0, index 0, a 4,660-byte proof that
its pinned verifier accepts under the key material and the approval digest
`dgN`; or the built-in WOTS D6 (code 3) with the facts of `D6Verifies` for
the index `I` and the `len` proof bytes at `ptr`. -/
def KeyPath (s : Sevm) (b : Devm) (r : RowData) (dgN I len : Nat) (ptr : B256) : Prop :=
  (builtinCode r.id = 1 ∧ r.height = 0 ∧ I = 0 ∧ len = 4660 ∧
    extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime ∧
    Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 r.material).toBytes ++ ((Nat.toB256 dgN).toBytes ++ s.data.sliceD ptr.toNat 4660 0))) ∨
  D6Verifies s b r.id r.material r.height dgN I len ptr

theorem KeyPath.state {a : Devm} {r : RowData} {dgN I len : Nat} {ptr : B256} (h : a.state = b.state)
    (k : KeyPath s b r dgN I len ptr) : KeyPath s a r dgN I len ptr := by
  rcases k with ⟨c, hh, hi, hl, hash, ok⟩ | d
  · exact .inl ⟨c, hh, hi, hl, (extHash_state h _).trans hash, ok.same h⟩
  · exact .inr (d.state h)

theorem KeyPath.height_le {r : RowData} {dgN I len : Nat} {ptr : B256} (k : KeyPath s b r dgN I len ptr) :
    r.height ≤ 64 := by
  rcases k with ⟨-, hh, -⟩ | d
  · omega
  · exact d.depth.2

/-- `_verify` for a key on either path: the walks of `verify_fwd` and
`verifyD6_fwd`, which have the same entry shape and budget. -/
theorem verifyKey_fwd {r : RowData} {y dgN I len f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 r.id) (hkN : mword M (y + 32) = Nat.toB256 r.material)
    (hhN : mword M (y + 128) = Nat.toB256 r.height)
    (gate : Gate s b r.id) (key : KeyPath s b r dgN I len ptr)
    (hidl : r.id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 60)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 len :: ptr :: Nat.toB256 I :: Nat.toB256 dgN :: Nat.toB256 y ::
      tag :: S) M G) t_172d_c122 (Ret0 L 3060000 M S G) := by
  rcases key with ⟨code1, height, rfl, rfl, hash, ok⟩ | d6
  · rw [height] at hhN
    exact verify_fwd fork hy hyf hid hkN hhN gate code1 hash ok hidl hLb wf fp al hL hM hf fin room gas
  · exact verifyD6_fwd fork hy hyf hid hkN hhN gate d6 hidl hLb wf fp al hL hM hf fin room gas

theorem ltCheck_one {a z : B256} (h : a.toNat < z.toNat) : (a <? z) = 1 := by
  simp only [B256.ltCheck]
  exact ite_eq_left (B256.lt_iff_toNat_lt_toNat.mpr h)

theorem low8l {a : Nat} (h : a < 256) : Bytes.toB256 [255] &&& Nat.toB256 a = Nat.toB256 a := by
  rw [lit255, low8', toNat_toB256']
  congr 1
  omega

theorem low64l {a : Nat} (h : a < 2^64) :
    Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] &&& Nat.toB256 a = Nat.toB256 a := by
  onorm
  rw [and64l, Nat.mod_eq_of_lt h]

theorem shl1 {k : Nat} (hk : k < 256) : Bytes.toB256 [1] <<< (Nat.toB256 k).toNat = Nat.toB256 (2^k) := by
  rw [toNat_toB256', Nat.mod_eq_of_lt (by omega), show Bytes.toB256 [1] = Nat.toB256 1 by onorm, shl_eq,
    Nat.one_mul]

/-- `(255 & h) - (255 & 1)` is `h - 1` for `1 ≤ h < 256`. -/
theorem dec8 {h : Nat} (lo : 1 ≤ h) (hi : h < 256) :
    (Bytes.toB256 [255] &&& Nat.toB256 h) - (Bytes.toB256 [255] &&& Nat.toB256 1) = Nat.toB256 (h - 1) := by
  rw [lit255, low8', low8', toNat_toB256', toNat_toB256']
  simp only [Nat.reducePow]
  rw [sub_lit (by omega) (by omega)]
  congr 1
  omega

/-- Entry 150, `uint8` subtraction, for `h - 1` with `1 ≤ h < 256`. -/
theorem dec150_fwd {h : Nat} (fork : CoveredFork s.benvStat.fork) (lo : 1 ≤ h) (hi : h < 256)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 h :: Nat.toB256 1 :: tag :: S) M G) t_4ae5_c150 (Leaf1B M S G 200) := by
  have push := fork.rules_push0
  unfold t_4ae5_c150
  fpay 60
  swalk 14
  rw [dec8 lo hi]
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h' => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero] at h'
    · revert h'
      decide
    · rw [lit255, toNat_toB256', toNat_toB256']
      simp only [Nat.reducePow]
      omega
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
