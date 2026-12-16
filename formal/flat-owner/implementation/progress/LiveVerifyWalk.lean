import FlatV.LiveBuiltinOriginal
import FlatV.LiveSurvival
import FlatV.PinnedCode

/-! One shape for every signature method: `VerifyWalk` says that `_verify` (entry 122)
returns for a given key, digest, index and proof slice, from any state with the same
storage and the same nonempty code, within a fixed memory room (enough for a configured
profile's adapter call), stack room and gas budget. The callers
(`edit`, `configure`) take it as a premise. Each method supplies it from its own premises:
`VerifyWalk.lsf` (built-in code 1, leanSPHINCS-f) and `VerifyWalk.original` (built-in code 2,
original leanSPHINCS) now; D6 (code 3) and the configured adapter table can supply it later
without changing the callers' statements. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b o : Devm}

/-- The memory above the free pointer a `_verify` walk may use: a profile and the ABI
encoding of a proof of up to 32,768 bytes (`abiSpace`), what a configured profile's adapter
call needs. The built-in methods need at most 6,656 bytes (code 2: profile, ABI head and a
5,684-byte proof). -/
def verifyRoom : Nat := 192 + abiSpace

/-- `_verify(key, digest, idx, proof)` (entry 122) returns for the key at `y` whose
profile, material and height words are `id`, `kN` and `hN`, with the proof slice `ptr`/`len`,
from every state that keeps `b`'s storage and nonempty code, with up to 60 stack words
below `tag`: memory grows by at most `verifyRoom` bytes above the free pointer and at most
3,060,000 gas is spent (beyond memory). -/
def VerifyWalk (s : Sevm) (b : Devm) (id kN hN dgN idx : Nat) (ptr len : B256) : Prop :=
  ∀ (a : Devm) (M : Mem) (S : List B256) (G y f L : Nat) (tag : B256), Preserves b a →
    128 ≤ y → y + 192 ≤ f → mword M y = Nat.toB256 id → mword M (y + 32) = Nat.toB256 kN →
    mword M (y + 128) = Nat.toB256 hN → L ≤ 2^32 → Mem.Wf M → mword M 64 = Nat.toB256 f →
    M.size % 32 = 0 → L % 32 = 0 → M.size ≤ L → f + verifyRoom ≤ L → f ≤ M.size → S.length ≤ 60 →
    3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size →
    Reaches prog s (St a (len :: ptr :: Nat.toB256 idx :: Nat.toB256 dgN :: Nat.toB256 y :: tag :: S) M G)
      t_172d_c122 (Ret0 L 3060000 M S G)

theorem Preserves.refl (b : Devm) : Preserves b b := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Preserves.of_state (h : o.state = b.state) : Preserves b o :=
  ⟨fun a => by unfold Devm.getStor Devm.getAcct; rw [h],
   fun a _ => by unfold Devm.getCode Devm.getAcct; rw [h]⟩

theorem Preserves.trans {a : Devm} (h : Preserves b o) (g : Preserves o a) : Preserves b a :=
  ⟨fun x => (g.stor x).trans (h.stor x), fun x ne => (g.code x (by rw [h.code x ne]; exact ne)).trans (h.code x ne)⟩

/-- A walk from `b` is a walk from every state that keeps `b`'s storage and nonempty code. -/
theorem VerifyWalk.mono {id kN hN dgN idx : Nat} {ptr len : B256} (w : VerifyWalk s b id kN hN dgN idx ptr len)
    (h : Preserves b o) : VerifyWalk s o id kN hN dgN idx ptr len :=
  fun a M S G y f L tag pr => w a M S G y f L tag (h.trans pr)

theorem Accepts.preserved {a : Devm} {addr : Adr} {input : Bytes} (ok : Accepts s b addr input)
    (ne : (b.getCode addr).toList ≠ []) (pr : Preserves b a) : Accepts s a addr input := by
  have c : a.state.getCode addr = b.state.getCode addr := pr.code addr ne
  refine ⟨ok.depth, by rw [c]; exact ok.plain, ok.regular, ?_⟩
  intro msg frame same gas
  rw [c] at frame
  refine ok.answer msg frame ?_ gas
  intro x nonempty
  have h : a.state.getCode x = b.state.getCode x := pr.code x nonempty
  exact (same x (by rwa [h])).trans h

theorem Gate.preserved {a : Devm} {id : Nat} (g : Gate s b id) (pr : Preserves b a) : Gate s a id :=
  (Gate.storage (funext pr.stor) id).mpr g

/-- Built-in code 1 (leanSPHINCS-f): the key's height and the index are 0, the proof has
4,660 bytes, the pinned verifier has its pinned code hash (so it has code, `pinned_code`) and answers one true word on
`key || digest || proof`. -/
theorem VerifyWalk.lsf {id kN dgN : Nat} {ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (gate : Gate s b id) (code1 : builtinCode id = 1) (hid : id < 2^256)
    (hash : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
      Nat.toB256 (builtinProfile 1).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 kN).toBytes ++ ((Nat.toB256 dgN).toBytes ++ s.data.sliceD ptr.toNat 4660 0))) :
    VerifyWalk s b id kN 0 dgN 0 ptr (Nat.toB256 4660) := by
  intro a M S G y f L tag pr hy hyf hk hm hh hLb wf fp al hL hM hf fin room gas
  unfold verifyRoom abiSpace at hf
  have pinned := pinned_code hash
  exact verify_fwd fork hy hyf hk hm hh (Gate.preserved gate pr) code1
    ((extHash_kept pinned (pr.code _ pinned)).trans hash) (ok.preserved pinned pr) hid hLb wf fp al hL hM
    (by omega) fin (by omega) gas

/-- Built-in code 2 (original leanSPHINCS): the key's height and the index are 0, the proof
has 5,684 bytes, the pinned verifier has its pinned code hash (so it has code, `pinned_code`) and answers one true word on
`verify(key << 128, key & ~(2^128-1), digest, proof)`. -/
theorem VerifyWalk.original {id kN dgN : Nat} {ptr : B256} (fork : CoveredFork s.benvStat.fork)
    (gate : Gate s b id) (code2 : builtinCode id = 2) (hid : id < 2^256)
    (hash : extHash b (Nat.toB256 (builtinProfile 2).dependency).toAdr =
      Nat.toB256 (builtinProfile 2).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 2).dependency).toAdr
      (originalInput s (Nat.toB256 kN) (Nat.toB256 dgN) ptr)) :
    VerifyWalk s b id kN 0 dgN 0 ptr (Nat.toB256 5684) := by
  intro a M S G y f L tag pr hy hyf hk hm hh hLb wf fp al hL hM hf fin room gas
  unfold verifyRoom abiSpace at hf
  have pinned := pinned_code hash
  exact verifyOriginal_fwd fork hy hyf hk hm hh (Gate.preserved gate pr) code2
    ((extHash_kept pinned (pr.code _ pinned)).trans hash) (ok.preserved pinned pr) hid hLb wf fp al hL hM
    (by omega) fin (by omega) gas

end Blanc.Lift.FlatSafeOwner.Live
