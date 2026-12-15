import FlatV.VoteDigestFinal
namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {G limit : Nat} {tag : B256} {S : List B256}

theorem digestMessage {dom caller : B256}
    (fork : CoveredFork s.benvStat.fork) (hp : Sign.pos s < 2^65)
    (hs : Sign.size s < 2^64) (fits : 96 ≤ Sign.size s)
    (size : M.size = 256) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256)
    (stack : S.length ≤ 24) (gas : 2000 ≤ G) (spent : limit ≤ G+17000) (upper : G ≤ limit) :
    Reaches prog s (St b (0 :: dom :: 0 :: Nat.toB256 (Sign.size s) ::
      Nat.toB256 (Sign.pos s) :: Nat.toB256 1 :: caller :: tag :: S)
      M G) t_2506_c146 (Finished limit 450) := by
  fpay 700
  fwalk 8
  fby rx_callRet rfl (cut (ptr := Sign.pos s) (a := 64) (z := 96)
    fork (by wroom) (by decide) fits hs)
  fwalk 4
  fby rx_callRet rfl (word (ptr := Sign.pos s+64) (by wroom) (by omega))
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 256) (i' := 64) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 6
  digestStore 288, 256, 9, size
  fwalk 2
  digestStore 320, 320, 6, size
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 256) (i' := 64) (n := 352)
    rfl (by digestSize size) (by decide) (by decide) (by mem_simp; exact fp) (by wroom)
  fwalk 6
  digestStore 256, 352, 3, size
  fwalk 2
  digestStore 64, 352, 3, size
  fwalk 1
  digestLength 256, 64, 352, size
  fwalk 3
  digestHash 288, 64, 352, 42, size
  refine finalHash (f := 352) (.inl ⟨rfl,by digestSize size⟩)
    (by mem_disch) ?_ stack (by omega) (by omega) (by omega)
  unfold mword
  rw [read_write_self (by mem_disch) (B256.length_toBytes _).symm]
  exact B256.toB256_toBytes _

end Blanc.Lift.FlatSafeOwner.Live.Vote
