import Flat.Safe.Chain
import Flat.Safe.Examples

namespace Flat.Safe.ChainTests
open Chain Examples

-- Use the same Safe, credentials, nonce and symbolic signature checks as
-- the copy tests. The label of the first batch determines its embedded call.
def later : Tx := ⟨alice,11,2⟩
def changed : Tx := ⟨alice,11,3⟩
def chain : Domain :=
  ⟨alice,10,8,hash,fun tx => if tx == a then some (hash later) else none⟩
def init : Point := ⟨10,fun _ => none⟩
def ready := bind chain init 0 (hash a)
def first := batch chain ready config (send a 0)
def second := batch chain first config (send later 2)
def firstSig : Reserve.Release := ⟨a,0⟩
def nextSig : Reserve.Release := ⟨later,2⟩

theorem planned_pair :
    Trace chain second second [nextSig,firstSig] ∧ second.nonce = 12 ∧
    first.log 2 = some (hash later) ∧ ¬Chain.permits chain ready.log nextSig := by
  have t0 : Trace chain ready ready [] :=
    .finalize (.request 0 (hash a) (.start 10))
  have t1 : Trace chain ready first [firstSig] :=
    .execute config (send a 0) (.sign _ t0 (by decide))
  have t2 : Trace chain first second [nextSig,firstSig] :=
    .execute config (send later 2) (.sign _ (.finalize t1) (by decide))
  exact ⟨.finalize t2,by decide,by decide,by decide⟩

/-- An abandoned or reverted batch cannot authorize its proposed successor.
Consumption of the nonce alone is insufficient even on a finalized chain. -/
theorem dropped_or_failed :
    Trace chain ready ready [firstSig] ∧
    ¬Chain.permits chain (batch chain ready config revertedA).log nextSig ∧
    (batch chain ready config {revertedA with allowsFailure := true}).nonce = 11 ∧
    ¬Chain.permits chain (batch chain ready config {revertedA with allowsFailure := true}).log nextSig ∧
    ¬Chain.permits chain (batch chain ready config {send a 0 with otherChecks := false}).log nextSig := by
  have t : Trace chain ready ready [] := .finalize (.request 0 (hash a) (.start 10))
  exact ⟨.discard (.execute config (send a 0) (.sign _ t (by decide))),by decide⟩

theorem changed_plan :
    ¬Chain.permits chain first.log ⟨changed,2⟩ ∧ ¬Chain.permits chain first.log ⟨changed,3⟩ ∧
    ¬Chain.permits chain (bind chain first 2 (hash changed)).log ⟨changed,2⟩ ∧
    Chain.permits chain (bind chain first 3 (hash changed)).log ⟨changed,3⟩ ∧
    Chain.permits chain (bind chain first 3 (hash changed)).log nextSig ∧
    (batch chain first config (send changed 3)).nonce = 12 := by decide

/-- A signer accepting provisional reads can see both conflicting values
on one canonical execution with a reorg. No WOTS signing is needed to
produce the two competing reservations. -/
def rival := bind chain init 0 (hash b)
theorem reorg :
    Trace chain init ready [] ∧ Trace chain init rival [] ∧
    Chain.permits chain ready.log firstSig ∧ Chain.permits chain rival.log ⟨b,0⟩ ∧
    hash a ≠ hash b ∧ ¬Chain.permits chain init.log firstSig ∧
    ¬Chain.permits chain (bind chain ready 0 (hash b)).log ⟨b,0⟩ := by
  have left : Trace chain init ready [] := .request 0 (hash a) (.start 10)
  exact ⟨left,.request 0 (hash b) (.discard left),by decide⟩

theorem wrong_domain :
    ¬Chain.permits chain ready.log ⟨remote,0⟩ ∧ ¬Chain.permits chain ready.log ⟨a,1⟩ ∧
    ¬Chain.permits chain (bind chain ready 3 (hash a)).log ⟨a,3⟩ ∧
    ¬Chain.permits chain (bind chain ready 1 (hash remote)).log ⟨remote,1⟩ := by decide

/-- One finalized checkpoint covers the whole predeclared plan. The
compliant device can sign the second payment first. Safe still enforces
the execution order. Neither payment carries a reservation call. -/
def upfront := bind chain (bind chain init 0 (hash b)) 2 (hash later)
def paid := batch chain upfront config (send b 0)
def finished := batch chain paid config (send later 2)

theorem upfront_pair :
    Trace chain upfront finished [⟨b,0⟩,nextSig] ∧
    (batch chain upfront config (send later 2)).nonce = 10 ∧
    finished.nonce = 12 ∧ upfront.log 1 = none ∧ upfront.log 3 = none := by
  have t : Trace chain upfront upfront [] :=
    .finalize (.request 2 (hash later) (.request 0 (hash b) (.start 10)))
  have signs : Trace chain upfront upfront [⟨b,0⟩,nextSig] :=
    .sign _ (.sign _ t (by decide)) (by decide)
  exact ⟨.execute config (send later 2) (.execute config (send b 0) signs), by decide⟩

end Flat.Safe.ChainTests
