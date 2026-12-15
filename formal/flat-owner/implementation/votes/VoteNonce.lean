import FlatV.VoteNonceCall

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {P : Outcome → Prop}

/-- Message signatures skip the counter check. For transaction signatures
the contract reads the signed nonce at byte 352, adds one without overflow,
and compares it with the nonce read from the caller. -/
theorem nonceGuard {a b₁ c e : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M (if Sign.kind s = 2 then 450 else 738) 100000) (aligned : M.size%32=0)
    (lo : (if Sign.kind s = 2 then 450 else 738) ≤ M.size)
    (high : M.size ≤ (if Sign.kind s = 2 then 450 else 738)+63)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (tx : Sign.kind s ≠ 2 → 384 ≤ Sign.size s ∧ Sign.nonce s+1 < 2^256 ∧ NonceAnswer s b)
    (stack : S.length ≤ 14) (gas : 700000 ≤ G) (bound : G < 2^256)
    (tail : ∀ u m g, Preserves b u → Room m (if Sign.kind s = 2 then 450 else 770) 100000 →
      m.size%32=0 → (if Sign.kind s = 2 then 450 else 770) ≤ m.size →
      m.size ≤ (if Sign.kind s = 2 then 450 else 770)+63 → G ≤ g+600000 →
      Reaches prog s (St u (Sign.voteNonce s :: Sign.flag s :: a :: b₁ :: c :: e ::
        Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: S) m g) t_16b3_c24 P) :
    Reaches prog s (St b (Sign.flag s :: a :: b₁ :: c :: e ::
      Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: S) M G) t_15e3_c129 P := by
  have push := fork.rules_push0
  by_cases msg : Sign.kind s = 2
  · simp only [Sign.voteNonce,ite_eq_left msg] at room lo high tail
    fpay 19
    fwalk 4
    fby rx_branchTo_succ (g := t_16b3_c24) (by rw [Sign.flag,ite_eq_left msg]; decide) rfl
    exact tail b M _ ⟨fun _ => rfl,fun _ _ => rfl⟩ room aligned lo high (by omega)
  obtain ⟨fits,small,ans⟩ := tx msg
  simp only [Sign.voteNonce,ite_eq_right msg] at room lo high tail
  fpay 289
  fwalk 4
  fby rx_btz (by rw [Sign.flag,ite_eq_right msg]; rfl)
  fwalk 6
  fby rx_callRet rfl (cut (ptr := Sign.pos s) (a := 352) (z := 384) fork
    (by wroom) (by decide) fits hs)
  fwalk 4
  fby rx_callRet rfl (word (ptr := Sign.pos s + 352) (by wroom) (by omega))
  fwalk 7
  fby rx_callRet rfl (plus (x := 1) (y := Sign.nonce s) (by wroom) (by omega))
  rw [Nat.add_comm 1]
  refine nonceCall fork room aligned lo high ans (by wroom) (by omega) (by omega) ?_
  exact fun u m g pre r sz paid => tail u m g pre r (by rw [sz]) (by omega) (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
