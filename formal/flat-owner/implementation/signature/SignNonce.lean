import FlatV.SignNonceCall

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def voteNonce (s : Sevm) := Nat.toB256 (if kind s = 2 then 0 else nonce s)

theorem nonceGuard {a b1 c e : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M (if kind s = 2 then 450 else 738) 1000000) (hp : pos s < 2^65)
    (p : SFunc.RunCut prog s [] (St b (flag s :: a :: b1 :: c :: e ::
      Nat.toB256 (size s) :: Nat.toB256 (pos s) :: S) M G) t_1501_c126 (.done (.returned d))) :
    (kind s ≠ 2 → nonce s + 1 < 2^256 ∧ NonceReply s b) ∧
    ∃ u m gas, u.getStor = b.getStor ∧ CodeKept b u ∧ Space m 100000 ∧
      SFunc.RunCut prog s [] (St u (voteNonce s :: flag s :: a :: b1 :: c :: e ::
        Nat.toB256 (size s) :: Nat.toB256 (pos s) :: S) m gas) t_15d1_c25 (.done (.returned d)) := by
  ow at p
  obrto p with kindEq
  swap
  · have msg : kind s = 2 := by
      by_contra bad
      rw [flag,ite_eq_right bad] at kindEq
      exact kindEq rfl
    rename_i gas
    refine ⟨fun ne => (ne msg).elim,b,M,gas,rfl,CodeKept.refl b,⟨_,room.wf,room.free,room.low,by split <;> omega⟩,?_⟩
    rw [voteNonce,ite_eq_left msg]
    exact p
  have tx : kind s ≠ 2 := by
    intro bad
    rw [flag,ite_eq_left bad] at kindEq
    contradiction
  rw [ite_eq_right tx] at room
  ow at p
  obtain ⟨_,_,a1,p⟩ := call (k := 147) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a1
  ow at p
  obtain ⟨_,_,a2,p⟩ := call (k := 148) (by decide) rfl p
  obtain ⟨_,rfl⟩ := loadWord a2
  ow at p
  onorm at p
  obtain ⟨_,_,a3,p⟩ := call (k := 149) (by decide) rfl p
  obtain ⟨_,rfl,bound⟩ := addWord a3
  have fits : cdw s (pos s + 352) < 2^256 := cdw_lt ..
  simp only [toNat_toB256',Nat.reducePow] at bound
  simp only [Nat.reducePow] at fits
  simp only [Nat.mod_eq_of_lt fits,Nat.reduceMod] at bound
  rw [add_eq,Nat.add_comm 1] at p
  obtain ⟨reply,u,m,g,st,kept,left,p⟩ := nonceCall fork room p
  rw [voteNonce,ite_eq_right tx]
  exact ⟨fun _ => ⟨by unfold nonce; omega,reply⟩,u,m,g,st,kept,left,p⟩

end Blanc.Lift.FlatSafeOwner.Sign
