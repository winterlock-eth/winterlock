import FlatV.RecoverFinishLogs
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {s : Sevm} {b c : Devm} {M : Mem} {f p G : Nat} {tag x y z oldRoot : B256}
    {S : List B256} {P : Outcome → Prop}

theorem finishAdmit (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f 50000) (size : M.size=f+24) (af : (f+24)%32=0)
    (high : f ≤ 77000) (outside : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (era : cdw s 36 < 2^64) (base : words s c = Reset.beginBase s (words s b))
    (stack : S.length ≤ 12) (gas : 60000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, m.size=f+32+24 → Room m f 50000 →
      Reset.PlanAt s m p → words s u = Reset.beginWords s (words s b) →
      (∀ a, u.getCode a=c.getCode a) → G ≤ g+60000 →
      Reaches prog s (St u (Nat.toB256 p :: Nat.toB256 6879 :: Nat.toB256 (cdw s 68) ::
        Nat.toB256 5523 :: x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) m g)
        (tailAt 148 t_1911_c137) P) :
    Reaches prog s (St c (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
      Nat.toB256 f :: x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) M G)
      (tailAt 82 t_1911_c137) P := by
  have push := fork.rules_push0
  have low := room.low
  have hi := room.high
  have lo := plan.lo
  have aligned : M.size%32=0 := by omega
  have enough : 96 ≤ M.size := by omega
  have ver : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    change words s c _ % _ = _
    rw [base]
    simp only [Reset.beginBase,Nat.zero_mod,Nat.zero_ne_one,↓reduceIte,Edit.put,Nat.zero_add,
      Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero,Nat.reducePow,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt era
  obtain ⟨sz,mem,keep⟩ :=
    scratchFrame (u := Nat.toB256 (cdw s 100)) (v := Nat.toB256 5) room enough
  fpay 10
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 140
  fwalk 3
  fby rx_mloadN (i':=p+64) (by onorm;omega) size af (by omega) plan.profile (by wroom)
  fwalk 1
  scratch0 aligned, enough
  fwalk 3
  scratch32 aligned, enough
  fwalk 2
  scratchK aligned, enough, (cdw s 100), 5
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 8
  onorm
  rw [mask64,ver,Config.packLow (sto_lt ..) era (by decide) Reset.clear64]
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine finishLogs fork write mem (sz.trans size) af high outside (plan.kept outside keep)
    stack (by omega) ?_
  intro u m g last space kept same code cost
  refine tail u m g last space kept ?_ ?_ (by omega)
  · rw [same]
    funext j
    simp only [words,sto_afterSload,sto_afterSstore,
      Nat.mod_eq_of_lt (Edit.put_lt (sto_lt ..) era (by decide : 0+64 ≤ 256))]
    unfold words at base
    rw [base]
    rfl
  · intro a
    rw [code,code_store,code_load,code_load]

end Blanc.Lift.FlatSafeOwner.Live.Recover
