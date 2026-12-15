import FlatV.RecoverFinishHash
import FlatV.LiveCommitManager
import FlatV.LiveRowWrite

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {f p G : Nat} {tag x y z oldRoot : B256}
    {S : List B256} {P : Outcome → Prop}

theorem finishBase (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (160+50000)) (size : M.size=f+24) (af : (f+24)%32=0)
    (high : f ≤ 77000) (outside : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (stack : S.length ≤ 12) (gas : 75000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, m.size=f+160+24 → Room m (f+160) 50000 →
      Reset.PlanAt s m p → words s u = Reset.beginBase s (words s b) →
      (∀ a, u.getCode a=b.getCode a) → G ≤ g+75000 →
      Reaches prog s (St u (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
        Nat.toB256 (f+160) :: x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) m g)
        (tailAt 82 t_1911_c137) P) :
    Reaches prog s (St b (x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) M G) t_1911_c137 P := by
  have push := fork.rules_push0
  have low := room.low
  have hi := room.high
  have wf := room.wf
  have lo := plan.lo
  fpay 30
  fwalk 2
  fby rx_mloadN (i':=p) (by onorm) size af (by omega) plan.era (by wroom)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 10
  onorm
  rw [Config.packLow (sto_lt ..) era (by decide) Reset.clear64]
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 2
  fby rx_mloadN (i':=64) rfl size af (by omega) room.free (by wroom)
  fwalk 7
  rowMove size -> a atIndex (f+32) withSize (f+64+24) padding 24
  fpay 40
  fwalk 3
  fby rx_mloadN (i':=p+32) (v:=Nat.toB256 (cdw s 68)) (by onorm)
    a (by omega) (by omega) (by mem_simp; exact plan.row) (by wroom)
  fwalk 5
  onorm
  rw [Nat.and_comm, and128, Nat.mod_eq_of_lt row]
  rowMove a -> c atIndex (f+64) withSize (f+96+24) padding 24
  fpay 40
  fwalk 2
  fby rx_mloadN (i':=p+64) (v:=Nat.toB256 (cdw s 100)) (by onorm)
    c (by omega) (by omega) (by mem_simp; exact plan.profile) (by wroom)
  fwalk 7
  rowMove c -> d atIndex (f+96) withSize (f+128+24) padding 24
  fpay 40
  fwalk 2
  fby rx_mloadN (i':=p+96) (v:=Nat.toB256 (cdw s 132)) (by onorm)
    d (by omega) (by omega) (by mem_simp; exact plan.material) (by wroom)
  fwalk 3
  rowMove d -> e atIndex (f+128) withSize (f+160+24) padding 24
  fpay 10
  fwalk 2
  rw [show Bytes.toB256 [160] + Nat.toB256 f = Nat.toB256 (f+160) by
    change Nat.toB256 160 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  refine finishHash fork write ⟨by mem_disch,by mem_simp; exact room.free,low,hi⟩
    e af ?_ (by wroom) (by omega) ?_
  · simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,
      Nat.add_assoc,Nat.reduceAdd]
    simp only [← toU8_append,kec_toU8,← List.append_assoc,Reset.planHash]
  intro m g sz space kept cost
  refine tail _ m g (sz.trans e) space (plan.kept outside (Keeps.thenKeep ?_ kept le_rfl)) ?_ ?_ (by omega)
  · intro j l h
    unfold mword
    mem_simp
  · funext j
    simp only [words,Reset.beginBase,sto_afterSstore,sto_afterSload,Reset.planHash,
      Nat.mod_eq_of_lt (Hk_lt _),Nat.mod_eq_of_lt (Edit.put_lt (sto_lt ..) era (by decide : 0+64 ≤ 256))]
    rfl
  · intro a
    simp only [code_store,code_load]

end Blanc.Lift.FlatSafeOwner.Live.Recover
