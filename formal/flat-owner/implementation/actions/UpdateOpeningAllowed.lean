import FlatV.UpdateOpeningIssue
import FlatV.LiveDigestRow

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256}

theorem allowed (fork : CoveredFork s.benvStat.fork) (size : 768 ≤ M.size)
    (aligned : M.size%32=0) (stack : S.length ≤ 14)
    (issuer : FreshRow s before (cdw s 4)) (ht : cdw s 36 < 2^128)
    (r : mword M 736 = Nat.toB256 (stored s before (cdw s 4)).rights)
    (a : mword M 640 = Nat.toB256 (stored s before (cdw s 4)).scope)
    (allow : Edit.Allowed s before) (fits : Edit.Fits s 68) (gas : 3000 ≤ G) :
    Reaches prog s (St b ((Nat.toB256 (Edit.lookup s before 36).stamp =? 0) ::
      Nat.toB256 68 :: Nat.toB256 576 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1a10_c120 (Permitted b G M S) := by
  obtain ⟨hs,era,epoch⟩ := issuer
  have fresh : Edit.lookup s before 4 = stored s before (cdw s 4) := by
    unfold stored words at era epoch
    simp only [Edit.lookup,lookupData,era,epoch,↓reduceIte]
    rfl
  have hr : (stored s before (cdw s 4)).rights < 256 := Nat.mod_lt _ (by decide)
  have ha : (stored s before (cdw s 4)).scope < 2^160 := Nat.mod_lt _ (by decide)
  simp only [Edit.Allowed,fresh,keyWord,Nat.reduceAdd,Nat.reducePow,Nat.reduceMod] at allow
  fpay 300
  fwalk 9
  by_cases eq : cdw s 4 = cdw s 36
  · fby rx_bz (by
      onorm
      rw [Nat.and_comm _ (cdw s 4), and128, Nat.mod_eq_of_lt hs, Nat.and_comm _ (cdw s 36),
        and128, Nat.mod_eq_of_lt ht]
      omega)
    rw [ite_eq_left eq] at allow
    exact rotate fork size aligned stack r a allow.1 allow.2.1 allow.2.2 hr ha (by omega) (by omega)
  fby rx_bs (by
    onorm
    rw [Nat.and_comm _ (cdw s 4), and128, Nat.mod_eq_of_lt hs, Nat.and_comm _ (cdw s 36),
      and128, Nat.mod_eq_of_lt ht]
    omega)
  rw [ite_eq_right eq] at allow
  have push := fork.rules_push0
  fwalk 4
  fby rx_mloadN (i' := 736) rfl rfl aligned size r (by wroom)
  fwalk 5
  have bit : (stored s before (cdw s 4)).rights &&& 1 ≤ 1 := Nat.and_le_right
  by_cases manage : (stored s before (cdw s 4)).rights &&& 1 ≠ 0
  · fby rx_branchTo_succ (j := 21) (g := t_14b6_c21) (by onorm; rw [Nat.and_comm]; omega) rfl
    fwalk 6
    refine ⟨_,?_,rx_ret⟩
    refine ⟨_,?_,rfl⟩
    omega
  fby rx_btz (by onorm; rw [Nat.and_comm]; omega)
  obtain ⟨group,vacant,tree,tx,scope⟩ := allow.resolve_left manage
  rw [vacant]
  exact issue fork size aligned stack r a group tree fits.depth tx scope hr ha (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
