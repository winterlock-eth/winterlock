import FlatV.VoteNonce
import FlatV.VoteEntryAbi
import FlatV.VoteSplit
import FlatV.VoteDigest

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem flagEq (hk : Sign.kind s ≤ 2) :
    ((Nat.toB256 (Sign.kind s) &&& Nat.toB256 255) =? Nat.toB256 2) = Sign.flag s := by
  unfold Sign.flag
  have cases : Sign.kind s = 0 ∨ Sign.kind s = 1 ∨ Sign.kind s = 2 := by omega
  rcases cases with h|h|h <;> rw [h] <;> decide

/-- Compose the envelope split, the exact caller-bound digest comparison
and the nonce check. The tail receives the original approval request and
the account read frame for the verifier. -/
theorem validateFront (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (hr : Sign.row s < 2^128) (hk : Sign.kind s ≤ 2) (cap : Sign.proofLen s ≤ 32768)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s)
    (digestEq : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (tx : Sign.kind s ≠ 2 → Sign.nonce s+1 < 2^256 ∧ NonceAnswer s b)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (aligned : M.size%32=0)
    (lo : 96 ≤ M.size) (hi : M.size ≤ 256) (stack : S.length ≤ 7) (gas : 3990000 ≤ G)
    (bound : G < 2^256)
    (tail : ∀ u m g, Preserves b u → Room m (if Sign.kind s = 2 then 450 else 770) 100000 →
      m.size%32=0 → (if Sign.kind s = 2 then 450 else 770) ≤ m.size →
      m.size ≤ (if Sign.kind s = 2 then 450 else 770)+63 → 3300000 ≤ g →
      Reaches prog s (St u (Sign.voteNonce s :: Sign.flag s ::
        Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
        Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: Nat.toB256 (Sign.size s) ::
        Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) :: tag :: S) m g) t_1790_c25 P) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 (Sign.asked s) :: tag :: S) M G) t_165b_c130 P := by
  have push := fork.rules_push0
  have enough : (if Sign.message s then 96 else 384) ≤ Sign.size s := by
    simp only [Sign.message,decide_eq_true_eq]
    unfold Sign.start at fits
    split <;> split at fits <;> omega
  have tx' : Sign.kind s ≠ 2 →
      384 ≤ Sign.size s ∧ Sign.nonce s+1 < 2^256 ∧ NonceAnswer s b := by
    intro ne
    simp only [Sign.message,decide_eq_true_eq,ite_eq_right ne] at enough
    exact ⟨enough,tx ne⟩
  let rest := Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
    Nat.toB256 (Sign.asked s) :: tag :: S
  obtain ⟨g,elen,eptr,paid,less,parts⟩ :=
    Vote.split (b := b) (M := M) (G := G-29) (tag := Nat.toB256 5737)
      (S := Nat.toB256 0 :: Nat.toB256 s.data.length :: Nat.toB256 0 :: Nat.toB256 0 :: rest)
      fork hp hs hr hk cap fits (by unfold rest; wroom) (by omega)
  let suffix := Nat.toB256 (Sign.asked s) :: Sign.flag s :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: rest
  obtain ⟨m,h,charged,below,room,al,low,high,hash⟩ :=
    digest (b := b) (message := Sign.message s) (G := g-74) (tag := Nat.toB256 5769)
      (S := suffix) fork hp hs enough wf fp aligned lo hi (by unfold suffix rest; wroom) (by omega)
  simp only [Sign.message,decide_eq_true_eq] at room low high
  rw [show (if Sign.message s then 1 else 0 : Nat) =
      (if Sign.kind s = 2 then 1 else 0) by simp [Sign.message]] at hash
  rw [show G = G-29+29 by omega]
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 5
  fby rx_callRet rfl parts
  unfold rest
  rw [show g = g-74+74 by omega]
  fwalk 17
  fby rx_eq (flagEq hk) (by wroom)
  fwalk 2
  fby rxCaller (by wroom)
  rw [show s.caller.toB256 = Nat.toB256 (Sign.account s) from (toB256_toNat _).symm]
  fwalk 4
  fby rx_callRet rfl hash
  unfold suffix rest
  rw [show h = h-17+17 by omega]
  fwalk 3
  fby rx_bs (by rw [digestEq]; simp only [B256.eqCheck,ite_true]; decide)
  refine nonceGuard fork room al low high hp hs tx' (by wroom) (by omega) (by omega) ?_
  exact fun u m j pre fr a l r cost => tail u m j pre fr a l r (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
