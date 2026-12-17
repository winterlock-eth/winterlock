import FlatV.RetireGate
import FlatV.PresenceInstructions
import OwnerEvm.Fwd
import Blanc.Lift.CodeSizeWalk

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {x : B256}
    {fs : List SFunc} {f : SFunc} {o : Outcome}

private theorem paid (b : Devm) (S : List B256) (M : Mem) (G c : Nat) :
    chargeGas c (St b S M (G+c)) = .ok (St b S M G) := by
  rw [chargeGas_eq_ok (by rw [St.gasLeft]; omega), St.gasLeft, Nat.add_sub_cancel]
  rfl

/-- EXTCODEHASH charges the access cost, leaves the account warm and
pushes the stored code hash, including the empty-account zero case. -/
theorem rx_extcodehash (fork : CoveredFork s.benvStat.fork) (room : S.length < 1024)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr)
      (extHash b x.toAdr :: S) M G) f o) :
    SFunc.RunExact fs s (St b (x :: S) M (G+temporalAccountAccessCost b x.toAdr))
      (.next (.reg .extcodehash) f) o := by
  refine .next (Ninst.runCompiled_reg (by decide) ?_) tail
  have avail : s.benvStat.rules.op.extCodeHash = true :=
    fork.cases (motive := fun f => (Fork.ruleSet f).op.extCodeHash = true) rfl rfl rfl rfl
  simp only [Rinst.runCore,avail,ite_true,fork.rules_access,fork.rules_coldAccountAccess,
    Devm.balReadAccount_of_bal_none fork.rules_bal_none]
  rw [show (St b (x::S) M _).popToAdr =
    .ok (x.toAdr, St b S M (G+temporalAccountAccessCost b x.toAdr)) from rfl]
  simp only [Except.bind_ok,temporalAccountAccessCost,temporalAccountAccessBase]
  by_cases warm : x.toAdr ∈ b.accessedAddresses
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_true,paid,Except.bind_ok]
    rw [Devm.push_eq_ok (devm := St b S M G) room]
    rfl
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_false]
    rw [show addAccessedAddress (St b S M (G+gasColdAccountAccess)) x.toAdr =
      St (addAccessedAddress b x.toAdr) S M (G+gasColdAccountAccess) from rfl,paid]
    simp only [Except.bind_ok]
    rw [Devm.push_eq_ok (devm := St (addAccessedAddress b x.toAdr) S M G) room]
    rfl

/-- The runtime probes EXTCODESIZE before EXTCODEHASH. On the second
probe the account is warm and there is no further state change. -/
theorem rx_hash_after_size (fork : CoveredFork s.benvStat.fork) (room : S.length < 1024)
    {hash : B256} (matchCode : CodeMatches b x.toAdr hash)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr)
      (hash :: S) M G) f o) :
    SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr) (x :: S) M (G+100))
      (.next (.reg .extcodehash) f) o := by
  have warm : x.toAdr ∈ (temporalAccountAccessBase b x.toAdr).accessedAddresses := by
    unfold temporalAccountAccessBase
    split
    · assumption
    · simp [addAccessedAddress_accessedAddresses]
  have cost : temporalAccountAccessCost (temporalAccountAccessBase b x.toAdr) x.toAdr = 100 :=
    ite_eq_left warm
  have same : temporalAccountAccessBase (temporalAccountAccessBase b x.toAdr) x.toAdr =
      temporalAccountAccessBase b x.toAdr := ite_eq_left warm
  rw [← cost]
  refine rx_extcodehash fork room ?_
  rw [same,hash_warm]
  have eq : extHash b x.toAdr = hash := by
    unfold extHash
    rw [ite_eq_right (fun empty => matchCode.1 empty.1)]
    exact matchCode.2
  rw [eq]
  exact tail

/-- EXTCODECOPY into memory already large enough: the access cost, the
word copy cost, no growth; the account is warm afterwards. Missing code
bytes read as zero (STOP). -/
theorem rx_extcodecopy (fork : CoveredFork s.benvStat.fork) {di ci sz : B256} {n : Nat}
    (hn : M.size = n) (h32 : n % 32 = 0) (hin : di.toNat + sz.toNat ≤ n)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr) S
      (M.write di.toNat ((b.getCode x.toAdr).sliceD ci.toNat sz.toNat (Linst.toUInt8 .stop))) G) f o) :
    SFunc.RunExact fs s (St b (x :: di :: ci :: sz :: S) M
      (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32)))
      (.next (.reg .extcodecopy) f) o := by
  refine .next (Ninst.runCompiled_reg (by decide) ?_) tail
  have ext : ∀ c, (St b S M c).extCost [⟨di.toNat, sz.toNat⟩] = 0 := fun c => by
    rw [St.extCost_eq hn, memExtSize_of_le h32 hin, Nat.sub_self]
  simp only [Rinst.runCore,fork.rules_access,fork.rules_coldAccountAccess,fork.rules_codeReadSurcharge,
    Devm.balReadAccount_of_bal_none fork.rules_bal_none]
  rw [show (St b (x::di::ci::sz::S) M _).popToAdr =
    .ok (x.toAdr, St b (di::ci::sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32)))
    from rfl]
  simp only [Except.bind_ok]
  rw [show (St b (di::ci::sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32))).popToNat =
    .ok (di.toNat, St b (ci::sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32)))
    from rfl]
  simp only [Except.bind_ok]
  rw [show (St b (ci::sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32))).popToNat =
    .ok (ci.toNat, St b (sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32)))
    from rfl]
  simp only [Except.bind_ok]
  rw [show (St b (sz::S) M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32))).popToNat =
    .ok (sz.toNat, St b S M (G + (temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32)))
    from rfl]
  simp only [Except.bind_ok,ext,Nat.add_zero,temporalAccountAccessCost,temporalAccountAccessBase]
  by_cases warm : x.toAdr ∈ b.accessedAddresses
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_true,paid,Except.bind_ok]
    rfl
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_false]
    rw [show addAccessedAddress (St b S M (G+(gasColdAccountAccess + gasCopy * ceilDiv sz.toNat 32))) x.toAdr =
      St (addAccessedAddress b x.toAdr) S M (G+(gasColdAccountAccess + gasCopy * ceilDiv sz.toNat 32)) from rfl,paid]
    rfl

theorem rx_extcodecopyC (fork : CoveredFork s.benvStat.fork) {di ci sz : B256} {n c : Nat}
    (hn : M.size = n) (h32 : n % 32 = 0) (hin : di.toNat + sz.toNat ≤ n)
    (hc : temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32 = c)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr) S
      (M.write di.toNat ((b.getCode x.toAdr).sliceD ci.toNat sz.toNat (Linst.toUInt8 .stop))) G) f o) :
    SFunc.RunExact fs s (St b (x :: di :: ci :: sz :: S) M (G + c)) (.next (.reg .extcodecopy) f) o := by
  subst hc
  exact rx_extcodecopy fork hn h32 hin tail

/-- An account access costs at most a cold access. -/
theorem access_le (b : Devm) (a : Adr) : temporalAccountAccessCost b a ≤ 2600 := by
  unfold temporalAccountAccessCost
  split <;> decide

/-- The second access to an account is warm. -/
theorem access_again (b : Devm) (a : Adr) :
    temporalAccountAccessCost (temporalAccountAccessBase b a) a = 100 := by
  have warm : a ∈ (temporalAccountAccessBase b a).accessedAddresses := by
    unfold temporalAccountAccessBase
    split
    · assumption
    · simp [addAccessedAddress_accessedAddresses]
  exact ite_eq_left warm

end Blanc.Lift.FlatSafeOwner.Live
