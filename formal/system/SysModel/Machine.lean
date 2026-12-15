import SysModel.Tx

namespace SysModel

/-- **The browser's one-time signature is the proved one-time machine's.** When `Tx.pick` gives key `k` for nonce `n`
and hash `h` over a log, from a one-time device of `formal/device`'s run model whose memory is that log as one tree from
nonce 0, not damaged and not stopped, there is a run that ends with the log the search keeps (the new record added when
the key is new) and one more signature: key `k`, nonce `n`, hash `h`. -/
theorem pick_runs {nonces n h k : Nat} {log : List Tx.Use} {fresh : Bool} (hp : Tx.pick nonces log n h = some (k, fresh))
    (d : Device.OneTime.Dev Nat) (hm : d.mem = ⟨0, nonces, log⟩) (hdm : d.damaged = false) (hst : d.stopped = false) :
    ∃ d', Device.OneTime.Reach d d' ∧ d'.mem = ⟨0, nonces, if fresh then log ++ [(k, h)] else log⟩ ∧
      d'.out = d.out ++ [⟨n, k, h⟩] := by
  simp only [Tx.pick] at hp
  split at hp
  · rename_i i hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨_, Device.OneTime.Reach.step (Device.OneTime.Reach.refl d)
      (Device.OneTime.Step.sign d n h i hdm (hm ▸ hd)), by simp [hm], rfl⟩
  · rename_i u hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨_, hdg, _⟩ := Device.OneTime.decide_write hd
    have hr := Device.OneTime.write_reads hd
    have hs := Device.OneTime.write_then_sign hd
    rw [hdg] at hr hs
    let d1 : Device.OneTime.Dev Nat := { d with stored := d.stored ++ [u], mem := ⟨0, nonces, log ++ [(u.index, h)]⟩ }
    have s1 : Device.OneTime.Step d d1 := Device.OneTime.Step.write d n h u _ hdm hst (hm ▸ hd) (hm ▸ hr)
    exact ⟨_, Device.OneTime.Reach.step (Device.OneTime.Reach.step (Device.OneTime.Reach.refl d) s1)
      (Device.OneTime.Step.sign d1 n h u.index hdm hs), by simp [d1], rfl⟩
  · simp at hp

end SysModel
