import FlatV.UpdateWriteKey

/-! The two events of `_install`: `LOG3` of a window inside memory paid out
of the potential, and the forward walk of the key encoder (entry 170,
returning through entry 11) that builds `Written`'s payload. The payloads
themselves come from the backward lemmas `Edit.opening` / `Edit.eventKey`. -/

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

/-- `LOG3` of a window inside memory. -/
theorem Reaches.log3P {i sz t1 t2 t3 : B256} {i' sz' : Nat} (hstatic : s.isStatic = false)
    (hi : i.toNat = i') (hsz : sz.toNat = sz') (al : M.size % 32 = 0) (hin : i' + sz' ≤ M.size)
    (gas : gLog + gLogdata * sz' + gLogtopic * 3 ≤ G)
    (k : ∀ g, g + (gLog + gLogdata * sz' + gLogtopic * 3) = G →
      Reaches fs s (St (b.addLog ⟨s.currentTarget, [t1, t2, t3], (M.read i' sz').1⟩) S M g) f P) :
    Reaches fs s (St b (i :: sz :: t1 :: t2 :: t3 :: S) M G) (.next (.reg (.log 3)) f) P :=
  Reaches.pay _ gas fun g eq => Reaches.back (fun _ r => rx_log3In hstatic hi hsz rfl al hin rfl r) (k g eq.symm)

end Blanc.Lift.Forward

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The key encoder (entry 170): the six key words read at `ptr` (inside
memory), written at `p`; returns `p + 192` with the memory below `p` kept. -/
theorem keyEnc_fwd {pp : B256} {ptr p f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpp : pp = Nat.toB256 p) (lower : 128 ≤ ptr) (inside : ptr + 192 ≤ M.size) (before : ptr + 192 ≤ p)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hp : p + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 990)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pp :: Nat.toB256 ptr :: tag :: S) M G) t_46f4_c170
      (RetQ L 400 M S G (p + 192) p (fun _ => True)) := by
  subst hpp
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_46f4_c170
  fpay 38
  fwalk 8
  rd (ptr)
  fwalk 1
  wr (p)
  pkeep kp p
  fpay 31
  fwalk 3
  rd (ptr + 32)
  fwalk 3
  wr (p + 32)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (ptr + 64)
  fwalk 4
  wr (p + 64)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (ptr + 96)
  fwalk 4
  wr (p + 96)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (ptr + 128)
  fwalk 4
  wr (p + 128)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (ptr + 160)
  fwalk 4
  wr (p + 160)
  pkeep kp p
  fpay 41
  fwalk 2
  refine Reaches.jump (g := t_0a22_c11) rfl ?_
  try unfold t_0a22_c11
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, trivial, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.Forward.Reaches.log3P
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.keyEnc_fwd
