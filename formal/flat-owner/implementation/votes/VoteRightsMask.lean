import FlatV.SignProof
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b : Devm} {M : Mem} {G f i : Nat} {tag : B256}
    {r : RowData} {S : List B256} {P : Outcome → Prop}

def rightArgs (s : Sevm) (i f : Nat) (S : List B256) : List B256 :=
  Nat.toB256 (i+128) :: Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 ::
  Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: S

private theorem rightBit {x y : Nat} (small : x < 256) (bit : y < 256) (ok : x &&& y ≠ 0) :
    B256.eqCheck (Nat.toB256 0) (Nat.toB256 255 &&& (Nat.toB256 x &&& Nat.toB256 y)) = 0 := by
  have bound : x &&& y < 256 := lt_of_le_of_lt (Nat.and_le_left ..) small
  rw [and_eq x y,Nat.mod_eq_of_lt (by omega : x<2^256),Nat.mod_eq_of_lt (by omega : y<2^256),
    and_eq,Nat.mod_eq_of_lt (by decide : 255<2^256),Nat.mod_eq_of_lt (by omega : x &&& y < 2^256),
    mask8,Nat.mod_eq_of_lt bound]
  onorm
  omega

private theorem maskPass (fork : CoveredFork s.benvStat.fork)
    (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s)) (hk : Sign.kind s ≤ 2)
    (bound : r.rights < 256) (right : r.rights &&& (if Sign.kind s = 2 then 16 else 8) ≠ 0)
    (aligned : M.size%32=0) (size : M.size = i+320+30) (stack : S.length ≤ 20) (gas : 200 ≤ G)
    (tail : ∀ g, G ≤ g+200 → Reaches prog s (St b (rightArgs s i f (tag :: S)) M g) t_26c8_c47 P) :
    Reaches prog s (St b (Nat.toB256 (if Sign.kind s = 2 then 16 else 8) ::
      rightArgs s i f (tag :: S)) M G) t_2673_c45 P := by
  have high := frame.room.high
  have push := fork.rules_push0
  have small : (if Sign.kind s = 2 then 16 else 8) < 256 := by split <;> decide
  have lane : (if Sign.kind s = 2 then 0 else Sign.kind s) ≤ 1 := by split <;> omega
  unfold rightArgs
  fpay 200
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 r.rights) (i' := i+288) (by onorm; omega) rfl aligned
    (by omega) frame.rights (by wroom)
  fwalk 4
  fby rx_eq (rightBit bound small right) (by wroom)
  fwalk 3
  fby rx_btz rfl
  fwalk 5
  fby rx_mloadN (v := Nat.toB256 (if Sign.kind s = 2 then 0 else Sign.kind s))
    (i' := f+160) (by onorm; omega) rfl aligned (by omega) vote.which (by wroom)
  fwalk 6
  fby rx_bs (by onorm; rw [mask8]; omega)
  exact tail _ (by omega)

theorem rightsFlag (fork : CoveredFork s.benvStat.fork)
    (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s)) (hk : Sign.kind s ≤ 2)
    (bound : r.rights < 256) (right : r.rights &&& (if Sign.kind s = 2 then 16 else 8) ≠ 0)
    (aligned : M.size%32=0) (size : M.size = i+320+30) (stack : S.length ≤ 20) (gas : 500 ≤ G)
    (tail : ∀ g, G ≤ g+500 → Reaches prog s (St b (rightArgs s i f (tag :: S)) M g) t_26c8_c47 P) :
    Reaches prog s (St b (Nat.toB256 0 :: rightArgs s i f (tag :: S)) M G) t_265a_c44 P := by
  have high := frame.room.high
  have pass : ∀ g, G ≤ g+200 → Reaches prog s
      (St b (Nat.toB256 (if Sign.kind s = 2 then 16 else 8) :: rightArgs s i f (tag :: S)) M g)
      t_2673_c45 P :=
    fun g paid => maskPass fork outside frame vote hk bound right aligned size stack
      (by omega) (fun u hu => tail u (by omega))
  unfold rightArgs
  fpay 200
  fwalk 3
  fby rx_btz rfl
  fwalk 4
  fby rx_mloadN (v := Sign.flag s) (i' := f+96) (by onorm; omega) rfl aligned
    (by omega) vote.message (by wroom)
  fwalk 1
  by_cases msg : Sign.kind s = 2
  · fby rx_bs (by rw [Sign.flag,ite_eq_left msg]; decide)
    fwalk 2
    rw [ite_eq_left msg] at pass
    exact pass _ (by omega)
  fby rx_bz (by rw [Sign.flag,ite_eq_right msg]; rfl)
  fwalk 2
  fby rx_jump (fs := prog) (j := 45) (g := t_2673_c45) rfl
  rw [ite_eq_right msg] at pass
  exact pass _ (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
