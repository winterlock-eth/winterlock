import FlatV.InitDecode
import OwnerEvm.Fwd

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag impl : B256} {S : List B256}

private theorem signedLT {f : SFunc} {o : Outcome} {x y : B256} (len : S.length < 1024)
    (tail : SFunc.RunExact prog s (St b (B256.sltCheck x y :: S) M G) f o) :
    SFunc.RunExact prog s (St b (x :: y :: S) M (G+3)) (.next (.reg .slt) f) o :=
  rx_binary (fn := B256.sltCheck) (c := 3) (by decide) (fun _ => rfl) rfl len tail

/-- `abi.decode(args, (address, bytes32))` on the two copied words: the
length check, the address width check and both loads. Memory is unchanged. -/
theorem build_decode (fork : CoveredFork s.benvStat.fork) (abi : Abi M impl pk) (size : M.size = 192)
    (low : impl.toNat < 2^160) (len : S.length ≤ 12) :
    SFunc.RunExact prog s (St b (Nat.toB256 128 :: Nat.toB256 192 :: tag :: S) M (G+128))
      t_09c0_c11 (.returned (St b (Nat.toB256 pk :: impl :: S) M G)) := by
  have shifts := fork.rules_shifts
  have zero := fork.rules_push0
  owalk 7
  refine signedLT (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 2
  refine rx_mloadN (i' := 128) (n := 192) (v := impl) rfl size (by decide) (by decide)
    abi.implementation (by wroom) ?_
  owalk 10
  refine rx_bs ?_ ?_
  · simp only [Nat.reducePow] at low
    rw [← toB256_toNat impl]
    change B256.eqCheck (Nat.toB256 impl.toNat) (Nat.toB256 impl.toNat &&& Nat.toB256 (2^160 - 1)) ≠ 0
    onorm
    exact id
  owalk 6
  refine rx_mloadN (i' := 160) (n := 192) (v := Nat.toB256 pk) rfl size (by decide) (by decide)
    abi.key (by wroom) ?_
  owalk 7
  exact rx_ret

end Blanc.Lift.Init.Member
