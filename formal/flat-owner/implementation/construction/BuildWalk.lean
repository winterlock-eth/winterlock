import OwnerEvm.Fwd

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {fs : List SFunc} {sevm : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

/-- An exact walk whose final machine can be named after the gas-dependent
steps. The postcondition also works at an internal return. -/
def Reaches (fs : List SFunc) (s : Sevm) (D : Devm) (f : SFunc) (P : Outcome → Prop) : Prop :=
  ∃ o, P o ∧ SFunc.RunExact fs s D f o

theorem Reaches.back {X Y : Devm} {g : SFunc}
    (hs : ∀ o, SFunc.RunExact fs sevm X g o → SFunc.RunExact fs sevm Y f o)
    (tail : Reaches fs sevm X g P) : Reaches fs sevm Y f P :=
  let ⟨o,q,h⟩ := tail
  ⟨o,q,hs o h⟩

theorem Reaches.pay (c : Nat) (hc : c ≤ G)
    (k : ∀ gas, G = gas + c → Reaches fs sevm (St b S M (gas + c)) f P) :
    Reaches fs sevm (St b S M G) f P := by
  have h := k (G-c) (by omega)
  rwa [Nat.sub_add_cancel hc] at h

theorem Reaches.sload {k' : B256} (hfork : CoveredFork sevm.benvStat.fork) (hG : 2100 ≤ G) (hroom : S.length < 1024)
    (k : ∀ G', G' ≤ G → G ≤ G' + 2100 →
      Reaches fs sevm (St (afterSload sevm b k') (b.getStorVal sevm.currentTarget k' :: S) M G') f P) :
    Reaches fs sevm (St b (k' :: S) M G) (.next (.reg .sload) f) P := by
  have hc := sload_le sevm b k'
  obtain ⟨p, q, hp⟩ := k (G - sloadCost sevm b k') (by omega) (by omega)
  refine ⟨p, q, rx_split (sloadCost sevm b k') (by omega) fun G' hG' => ?_⟩
  obtain rfl : G' = G - sloadCost sevm b k' := by omega
  exact rx_sload_selC hfork rfl hroom hp

/-- `SSTORE` paying its own charge, from gas that covers a cold fresh set above the stipend; what is left is
between `G - 22100` and `G`. -/
theorem Reaches.sstore {k' v : B256} (hfork : CoveredFork sevm.benvStat.fork) (hstatic : sevm.isStatic = false)
    (hG : 24401 ≤ G)
    (k : ∀ G', G' ≤ G → G ≤ G' + 22100 → Reaches fs sevm (St (afterSstore sevm b k' v) S M G') f P) :
    Reaches fs sevm (St b (k' :: v :: S) M G) (.next (.reg .sstore) f) P := by
  have hc := sstore_le sevm b k' v
  obtain ⟨p, q, hp⟩ := k (G - sstoreCost sevm b k' v) (by omega) (by omega)
  refine ⟨p, q, rx_split (sstoreCost sevm b k' v) (by omega) fun G' hG' => ?_⟩
  obtain rfl : G' = G - sstoreCost sevm b k' v := by omega
  exact rx_sstoreC hfork rfl (by simp only [gCallStipend]; omega) hstatic hp

macro "fwalk " n:num : tactic => `(tactic| iterate $n
  refine Reaches.back (fun _ h => by
    first | ostep | refine rx_not rfl (by wroom) ?_ | refine rx_div rfl (by wroom) ?_
    exact h) ?_)

macro "fby " t:term : tactic => `(tactic| refine Reaches.back (fun _ h => $t h) ?_)
macro "fpay " c:term : tactic => `(tactic| refine Reaches.pay $c (by omega) fun _ _ => ?_)

end Blanc.Lift.Forward
