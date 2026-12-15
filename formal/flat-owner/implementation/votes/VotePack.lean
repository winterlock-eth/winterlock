import FlatV.LiveRowWrite
import FlatV.SignApproval

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {s : Sevm} {b : Devm} {M : Mem} {f i G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem packAt {z pad : Nat} (small : pad < 32) (fork : CoveredFork s.benvStat.fork)
    (size : M.size = i+pad) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 i)
    (lo : 128 ≤ f) (outside : f+192 ≤ i) (hi : i ≤ 2000) (al : (i+pad)%32=0)
    (row : mword M f = Nat.toB256 z) (stack : S.length ≤ 29) (gas : 3000 ≤ G)
    (tail : ∀ (m : Mem) (g : Nat), m.size = i+224+pad → Mem.Wf m →
      mword m 64 = Nat.toB256 i → G ≤ g+3000 →
      Reaches prog s (St b (Nat.toB256 2064 :: Nat.toB256 (i+224) :: Nat.toB256 z ::
        Nat.toB256 6 :: Nat.toB256 2091 :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S) m g)
        (.callNext 123 t_082b_c6) P) :
    Reaches prog s (St b (Nat.toB256 f :: tag :: S) M G) t_078a_c82 P := by
  have push := fork.rules_push0
  fpay 100
  fwalk 7
  fby rx_mloadN (v := Nat.toB256 z) (i' := f) (by onorm) size al (by omega)
    row (by wroom)
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 i) (i' := 64) rfl size al (by omega) fp (by wroom)
  fwalk 13
  onorm
  rw [show 32+i+192 = i+224 by omega]
  fby rx_mloadN (i' := f) (by onorm) size al (by omega) rfl (by wroom)
  fwalk 2
  rowMove size -> a atIndex (i+32) withSize (i+64+pad) padding pad
  fpay 40
  fwalk 4
  fby rx_mloadN (i' := f+32) (by onorm) a (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove a -> a1 atIndex (i+64) withSize (i+96+pad) padding pad
  fpay 40
  fwalk 3
  fby rx_mloadN (i' := f+64) (by onorm) a1 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  rowMove a1 -> a2 atIndex (i+96) withSize (i+128+pad) padding pad
  fpay 40
  fwalk 3
  fby rx_mloadN (i' := f+96) (by onorm) a2 (by omega) (by omega) rfl (by wroom)
  fwalk 5
  rowMove a2 -> a3 atIndex (i+128) withSize (i+160+pad) padding pad
  fpay 40
  fwalk 3
  fby rx_mloadN (i' := f+128) (by onorm) a3 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  rowMove a3 -> a4 atIndex (i+160) withSize (i+192+pad) padding pad
  fpay 40
  fwalk 4
  fby rx_mloadN (i' := f+160) (by onorm) a4 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove a4 -> a5 atIndex (i+192) withSize (i+224+pad) padding pad
  fpay 20
  fwalk 4
  refine tail _ _ a5 ?_ ?_ ?_
  · mem_disch
  · unfold mword
    mem_simp
    exact fp
  · omega

/-- Pack the six fields after the reserved length word. The 30 extra
bytes are the remainder of the last memory word after the Safe digest. -/
theorem pack (fork : CoveredFork s.benvStat.fork)
    (size : M.size = i+30) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 i)
    (lo : 128 ≤ f) (outside : f+192 ≤ i) (hi : i ≤ 2000) (al : (i+30)%32=0)
    (row : mword M f = Nat.toB256 (Sign.row s)) (stack : S.length ≤ 29) (gas : 3000 ≤ G)
    (tail : ∀ (m : Mem) (g : Nat), m.size = i+224+30 → Mem.Wf m →
      mword m 64 = Nat.toB256 i → G ≤ g+3000 →
      Reaches prog s (St b (Nat.toB256 2064 :: Nat.toB256 (i+224) :: Nat.toB256 (Sign.row s) ::
        Nat.toB256 6 :: Nat.toB256 2091 :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S) m g)
        (.callNext 123 t_082b_c6) P) :
    Reaches prog s (St b (Nat.toB256 f :: tag :: S) M G) t_078a_c82 P := by
  exact packAt (pad:=30) (by decide) fork size wf fp lo outside hi al row stack gas tail

end Blanc.Lift.FlatSafeOwner.Live.Vote
