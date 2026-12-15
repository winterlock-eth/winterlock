import FlatV.HookParsed
import FlatV.HookApprove

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {nonce threshold cap : Nat} {rows : Nat → Nat → Bundle.Live}

/-- Only successful rowAt answers on the initial storage snapshot
and at an owner with the pinned code hash enter this premise. -/
def Rows (s : Sevm) (initial : Devm) (threshold : Nat) (rows : Nat → Nat → Bundle.Live) :=
  Bundle.Answers s initial ownerRuntime (offset s) threshold rows

/-- One row response, two decoded structs and the largest preview. -/
def stride := 608 + workspace

def Ready (initial : Devm) (remaining : Nat) (before : Devm) (m : Mem) :=
  Bundle.StableFrame initial before ∧ ∃ f, Room m f (remaining * stride)

def Passed (s : Sevm) (b : Devm) (nonce cap : Nat) (rows : Nat → Nat → Bundle.Live) (x : Bundle.Part) :=
  Bundle.Split x nonce ∧ ∃ before,
    Bundle.Verified b (permissions s b) cap rows x before ∧
    CodeMatches before (Nat.toB256 x.owner).toAdr (Nat.toB256 ownerRuntime)

theorem each (sound : Internal cap) (fork : CoveredFork s.benvStat.fork)
    (small : length s < 2^64) (ptr : offset s < 2^66)
    (span : offset s + length s ≤ s.data.length) (hn : nonce+1 < 2^256) (answer : Rows s b threshold rows) :
    Step s nonce (offset s) (length s) (65*threshold) (Ready b) (Passed s b nonce cap rows) := by
  intro remaining before after mem x initial header saw
  obtain ⟨i,positioned,owner⟩ := header
  obtain ⟨stable,f,room⟩ := initial
  rw [Nat.succ_mul,Nat.add_comm,stride,Nat.add_assoc] at room
  have addr := saw.1
  have size := saw.2.1
  obtain ⟨split,code,covered,bytes,_,_,_,seen,_,state,p⟩ := countedAt fork small ptr span hn saw
  have same := stable.trans (Bundle.StableFrame.of_state state)
  have response := answer seen x.owner (Bundle.row x) same addr split.addressable
    ⟨i,remaining,positioned,owner⟩ (code_transport state.symm code)
  obtain ⟨u,_,_,keep,record,p⟩ := Row.call fork addr split.addressable response room p
  have limit := split.fits
  have base : evidenceAt s x < 2^68 := by unfold evidenceAt position; omega
  have tiny : (Bundle.evidence x).length < 2^64 := by rw [Bundle.evidence,List.length_drop]; omega
  obtain ⟨active,approved,post,space⟩ := Row.approve (live:=rows x.owner (Bundle.row x)) fork sound
    tiny base covered record p
  rw [samePermissions s (same.trans keep).stor,← bytes] at approved
  exact ⟨⟨(same.trans keep).trans (Bundle.StableFrame.of_state post),space⟩,split,before,⟨stable,active,approved⟩,code⟩

def Sound (cap : Nat) :=
  ∀ {s : Sevm} {b d : Devm} {nonce threshold : Nat} {rows : Nat → Nat → Bundle.Live},
    CoveredFork s.benvStat.fork → s.code = code → Exec.FreshEntry s b →
    cdw s 0 / 2^224 = selector → Exec 0 s b (.ok d) →
    Replies s b nonce threshold → 65*threshold ≤ length s → Rows s b threshold rows →
    ∃ xs, Bundle.Parsed (bundle s) s.caller.toB256.toNat account threshold nonce ownerRuntime
      xs (Bundle.Verified b (permissions s b) cap rows)

/-- Lift the successful hook as a whole, sharing the internal preview
proof with the public preview ABI. -/
theorem compiled (sound : Internal cap) : Sound cap := by
  intro s b d nonce threshold rows fork image fresh sel run replies fixed answer
  obtain ⟨ptr,small,span,caller,u,m,f,_,_,_,stable,room,p⟩ := beginLoop fork image fresh sel run replies
  have hi := room.high
  have start : Ready b threshold u m := by
    refine ⟨stable,f,room.wf,room.free,room.low,?_⟩
    unfold stride workspace
    omega
  have step : Step s nonce (offset s) (length s) (65*threshold) (Ready b) (Passed s b nonce cap rows) :=
    each sound fork small ptr span replies.nonceBound answer
  obtain ⟨xs,parsed,_,_,_,all⟩ :=
    fromLoop (inv:=Ready b) (fact:=Passed s b nonce cap rows) fork small ptr span fixed (@step) start p
  refine ⟨xs,caller,replies.nonceBound,parsed,?_⟩
  intro x hx
  obtain ⟨split,before,ok,h,hash⟩ := all x hx
  exact ⟨split,before,ok,h,pin hash⟩

end Blanc.Lift.FlatTransactionGuard.Hook
