import FlatV.LiveFront
import FlatV.Retire
import FlatV.LiveEntry
import FlatV.LiveApprove

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {G : Nat}

def ApprovesRetirement (s : Sevm) (b : Devm) :=
  let r := stored s b (cdw s 4)
  Approval s b r.id r.material 0 r.height (retireWord s b) (proofPtr s) (proofLen s)

/-- Preconditions on a retirement, read before any instruction executes.
The separation requirement concerns the two words actually changed. -/
structure ReadyRetirement (s : Sevm) (b : Devm) : Prop where
  write : s.isStatic = false
  group : cdw s 36 < 2^64
  other : cdw s 4 / 2^64 ≠ cdw s 36
  issuer : CanManage s b (cdw s 4)
  survivor : CanManage s b (cdw s 100)
  sep : Untouched s b (cdw s 100) (slotOf s b)
  nonwrap : epochOf s b (slotOf s b) + 1 < 2^64
  cap : (proofLen s).toNat ≤ 32768
  approval : ApprovesRetirement s b

theorem retire_body (fork : CoveredFork s.benvStat.fork) (ready : ReadyRetirement s b)
    (gas : 3400010 ≤ G) :
    ∃ (v : Devm) (N : Mem) (g : Nat),
      SFunc.RunExact prog s (St b [Nat.toB256 (cdw s 100), proofLen s, proofPtr s,
        Nat.toB256 (cdw s 36), Nat.toB256 (cdw s 4), Nat.toB256 433,
        Nat.toB256 retireSelector] startMem G) t_1177_c59
        (.returned (St v [Nat.toB256 retireSelector] N (g+1))) := by
  let P := fun o => ∃ v N g, o = Outcome.returned (St v [Nat.toB256 retireSelector] N (g+1))
  suffices Reaches prog s (St b [Nat.toB256 (cdw s 100), proofLen s, proofPtr s,
      Nat.toB256 (cdw s 36), Nat.toB256 (cdw s 4), Nat.toB256 433,
      Nat.toB256 retireSelector] startMem G) t_1177_c59 P by
    obtain ⟨_,⟨v,N,g,rfl⟩,run⟩ := this
    exact ⟨v,N,g,run⟩
  refine retireFront fork startRoom startSize ready.issuer ready.group ready.other
    (by decide) (by omega) ?_
  intro u m h st sz wf fp id key height cost
  obtain ⟨_,⟨c,T,j,f,pr,spent,room,low,align,inside,al,high,_,rfl⟩,approved⟩ :=
    approve (G:=h-8) (k:=1408) (f:=2688) (idx:=0) (tag:=Nat.toB256 4610)
      (S:=[Nat.toB256 (cdw s 100), proofLen s, proofPtr s, Nat.toB256 (cdw s 36),
        Nat.toB256 (cdw s 4), Nat.toB256 433, Nat.toB256 retireSelector])
      fork st (by decide) (by omega) (by decide) (by decide) (by omega) (by omega) (by omega)
      wf fp id key height ready.issuer.enabled ready.approval ready.cap (by decide)
      (Nat.mod_lt _ (by decide : 0 < 256)) (by wroom) (by omega)
  obtain ⟨v,N,g,feeBound,run⟩ :=
    commit_after (n:=0) (G:=j) (l:=proofLen s) (ptr:=proofPtr s) (z:=Nat.toB256 (cdw s 4))
      (t:=Nat.toB256 433) (S:=[Nat.toB256 retireSelector])
      pr fork ready.write ⟨room.wf,room.free,room.low,by omega⟩ (by omega) (by omega) (by omega) al (by omega)
      align (by decide) (by decide) (by omega) ready.group ready.nonwrap ready.survivor ready.sep
  refine ⟨.returned (St v [Nat.toB256 retireSelector] N g),⟨v,N,g-1,?_⟩,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
  · rw [show h = h-8+8 by omega]
    exact rx_callRet (d:=Nat.toB256 5209) (j:=92) rfl approved run

/-- Sufficient frame gas, including the entire verifier stipend. Neither
a successful owner execution nor a post-state manager check is assumed. -/
theorem retire_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector) (off : cdw s 68 = 128)
    (fits : 164 + cdw s 132 ≤ s.data.length) (hi : s.data.length < 2^64)
    (ready : ReadyRetirement s b) (gas : 3410000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Retired s b post ∧ Checks s b post ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post,⟨run⟩,unique⟩ := retireEntry image fresh fork value sel off fits hi ready.issuer.width ready.group
    ready.survivor.width (by omega) fun _ _ => retire_body fork ready (by omega)
  obtain ⟨effect,checks⟩ := retire_checked image fresh fork sel run
  exact ⟨post,⟨run⟩,effect,checks,unique⟩

end Blanc.Lift.FlatSafeOwner.Live
