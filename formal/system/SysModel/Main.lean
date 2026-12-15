import SysModel.Search
import SysModel.Tx

namespace SysModel

def txBase : Tx.Cfg :=
  { nonces := 2, txs := 2, rollback := false, copy := false, crash := false, stale := true, service := true,
    refused := false }

def txScenarios : List (String × String × Tx.Cfg) := [
  ("ot-plain", "one browser, nothing goes wrong", txBase),
  ("ot-rollback", "the profile restored from a backup; requests kept by the relayer or Safe's service",
    { txBase with rollback := true, crash := true }),
  ("ot-rollback-refused", "as ot-rollback, and a request may be refused by the relayer with Safe's service away",
    { txBase with rollback := true, crash := true, refused := true }),
  ("ot-rollback-refused-nowire", "as ot-rollback-refused, but nobody reads the requests on their way",
    { txBase with rollback := true, crash := true, refused := true, wire := false }),
  ("ot-rollback-lost", "as ot-rollback, and a request may be lost on its way after it left",
    { txBase with rollback := true, crash := true, lost := true }),
  ("ot-rollback-relayer-only", "as ot-rollback-refused, with Safe's service away throughout",
    { txBase with rollback := true, crash := true, refused := true, service := false }),
  ("ot-copy", "the profile copied to a second browser; requests may be refused",
    { txBase with copy := true, refused := true }),
  ("ot-rollback-no-check", "as ot-rollback, without the stale-log check", { txBase with rollback := true, stale := false })]

def txChecks (_ : Tx.Cfg) : List (Check Tx.S) := [⟨"P1 one hash per one-time key, over every signature that left", true, Tx.p1⟩]

def runOne (name : String) (depth maxStates : Nat) : IO UInt32 := do
  if let some (_, what, cfg) := txScenarios.find? (·.1 == name) then
    IO.println s!"== {name}: {what}"
    let t0 ← IO.monoMsNow
    let r ← search (Tx.next cfg) Tx.Label.show Tx.init (txChecks cfg) depth maxStates
    let t1 ← IO.monoMsNow
    report (txChecks cfg) r ((t1 - t0) / 1000)
    return 0
  IO.eprintln s!"Unknown scenario {name}. Choose from {txScenarios.map (·.1)}"
  return 1

end SysModel

def main (args : List String) : IO UInt32 := do
  match args with
  | [name] => return ← SysModel.runOne name 7 1000000
  | [name, depth] =>
    if let some d := depth.toNat? then return ← SysModel.runOne name d 1000000
  | [name, depth, bound] =>
    if let (some d, some m) := (depth.toNat?, bound.toNat?) then return ← SysModel.runOne name d m
  | _ => pure ()
  IO.eprintln s!"Usage: search <scenario> [depth] [max states]. Scenarios: {SysModel.txScenarios.map (·.1)}"
  return 1
