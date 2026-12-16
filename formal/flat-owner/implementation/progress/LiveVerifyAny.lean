import FlatV.LiveVerifyTable

/-! `_verify` (entry 122) for either kind of key the owner accepts without a
hypothesis on its own execution: the built-in leanSPHINCS-f profile (code 1,
`verify_fwd`) or a configured table profile (code 0, `verifyTable_fwd`). -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- What `_verify` needs to accept a proof for a key of profile `id`, material
`kN` and height `hN`, a digest `dgN`, a one-time index `iN` and the `n` proof
bytes at `ptr`: either the built-in leanSPHINCS-f profile, with height, index
zero and 4,660 bytes, whose pinned verifier has its pinned code hash and answers
one true word on `key || digest || proof`; or a configured table profile whose
adapter and dependency are present and whose adapter answers one true word on
`adapterInputAt`. -/
def Verifies (s : Sevm) (b : Devm) (id kN hN dgN iN n : Nat) (ptr : B256) : Prop :=
  (builtinCode id = 1 ∧ hN = 0 ∧ iN = 0 ∧ n = 4660 ∧
    extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime ∧
    Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 kN).toBytes ++ ((Nat.toB256 dgN).toBytes ++ s.data.sliceD ptr.toNat 4660 0))) ∨
  (builtinCode id = 0 ∧ n ≤ 32768 ∧ iN < 2^64 ∧ hN < 2^8 ∧
    ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot id 4)) ∧
    Accepts s b (Nat.toB256 (tableAt (sto b s.currentTarget) (mapSlot id 4)).adapter).toAdr
      (adapterInputAt (tableAt (sto b s.currentTarget) (mapSlot id 4)) kN dgN iN hN
        (s.data.sliceD ptr.toNat n 0)))

section
variable {id kN hN dgN iN n : Nat} {ptr : B256}

/-- Both cases depend on the account state only. -/
theorem Verifies.state {a : Devm} (h : a.state = b.state) (v : Verifies s b id kN hN dgN iN n ptr) :
    Verifies s a id kN hN dgN iN n ptr := by
  rcases v with ⟨c, h0, i0, n0, hash, ok⟩ | ⟨c, hn, hi, hh, pres, ok⟩
  · exact Or.inl ⟨c, h0, i0, n0, (extHash_state h _).trans hash, ok.same h⟩
  · refine Or.inr ⟨c, hn, hi, hh, ?_, ?_⟩
    · rw [sto_state h]
      exact (ProfilePresent.state h _).mpr pres
    · rw [sto_state h]
      exact ok.same h

theorem Verifies.len (v : Verifies s b id kN hN dgN iN n ptr) : n ≤ 32768 := by
  rcases v with ⟨-, -, -, rfl, -⟩ | ⟨-, hn, -⟩
  · decide
  · exact hn

theorem Verifies.index (v : Verifies s b id kN hN dgN iN n ptr) : iN < 2^64 := by
  rcases v with ⟨-, -, rfl, -⟩ | ⟨-, -, hi, -⟩
  · decide
  · exact hi

theorem Verifies.height (v : Verifies s b id kN hN dgN iN n ptr) : hN < 2^8 := by
  rcases v with ⟨-, rfl, -⟩ | ⟨-, -, -, hh, -⟩
  · decide
  · exact hh

end

/-- `_verify` for a key at `y` that `Verifies`: the built-in or the table path. -/
theorem verifyAny_fwd {y id kN hN n iN dgN f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 id) (hkN : mword M (y + 32) = Nat.toB256 kN)
    (hhN : mword M (y + 128) = Nat.toB256 hN)
    (gate : Gate s b id) (v : Verifies s b id kN hN dgN iN n ptr) (hidl : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + verifySpace ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 20)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 n :: ptr :: Nat.toB256 iN :: Nat.toB256 dgN :: Nat.toB256 y ::
      tag :: S) M G) t_172d_c122 (Ret0 L 3060000 M S G) := by
  unfold verifySpace abiSpace at hf
  rcases v with ⟨c, rfl, rfl, rfl, hash, ok⟩ | ⟨c, hn, hi, hh, pres, ok⟩
  · exact verify_fwd fork hy hyf hid hkN hhN gate c hash ok hidl hLb wf fp al hL hM (by omega) fin (by omega) gas
  · exact verifyTable_fwd fork hy hyf hid hkN hhN gate c pres ok hidl hn hi hh hLb wf fp al hL hM
      (by unfold abiSpace; omega) fin room gas

end Blanc.Lift.FlatSafeOwner.Live
