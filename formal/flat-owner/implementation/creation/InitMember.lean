import FlatV.InitStorage
import FlatV.InitSettlement

/-! A successful creation message, from the frame entry to the installed member. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.FlatSafeOwner (extHash)
open _root_.Blanc.Lift.FlatSafeOwner.Init (empty_storage deposit)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s : Sevm} {b d : Devm} {msg : Msg} {raw post : Devm} {pk : Nat}

/-- From PC zero of the full creation image on an empty store: both code
hashes, the one storage word, the four events and the returned code. -/
theorem constructor_run (image : s.code = creation (args pk)) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (empty : ∀ j, sto b s.currentTarget j = 0)
    (run : Exec 0 s b (.ok d)) : Constructed s b d pk ∧ Written s d :=
  have out := path image fresh fork (empty 0) run
  ⟨out, written out empty⟩

abbrev frame (msg : Msg) := initSevm (processCreateMessage.msg msg)
abbrev entry (msg : Msg) := initDevm (processCreateMessage.msg msg)

theorem constructor_frame (image : msg.code = creation (args pk)) (fork : CoveredFork msg.benv.stat.fork)
    (run : Runs 0 (frame msg) (entry msg) (.ok d)) :
    Constructed (frame msg) (entry msg) d pk ∧ Written (frame msg) d ∧ d.logs = announceLogs (frame msg) pk := by
  have noLogs : (entry msg).logs = [] := initDevm_logs fork.rules_stateGas_none
  have emptyStore : ∀ j, sto (entry msg) (frame msg).currentTarget j = 0 := by
    intro j
    have empty : (entry msg).getStor (frame msg).currentTarget = .empty := empty_storage msg
    change (((entry msg).getStor (frame msg).currentTarget).get (Nat.toB256 j)).toNat = 0
    rw [empty,Stor.get_eq_getD_find?,Stor.find?_empty]
    rfl
  obtain ⟨out,w⟩ := constructor_run (d := d) (s := frame msg) (b := entry msg) image ⟨rfl,rfl⟩ fork
    emptyStore run.some
  refine ⟨out,w,?_⟩
  rw [out.logs,noLogs,List.nil_append]

/-- The new member: its code is the proxy followed by its key, both code
hashes were checked, its storage is the creation time in slot 0 and nothing
else, and the creation emitted exactly the four bootstrap events. -/
structure Installed (msg : Msg) (post : Devm) (pk : Nat) : Prop where
  clean : post.error = none
  runtime : post.getCode msg.currentTarget = FlatProxy.runtime (Nat.toB256 pk)
  implementation : extHash (entry msg) FlatProxy.implementation.toAdr = Nat.toB256 runtimeHash
  verifier : extHash (entry msg) (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash
  material : Nat.toB256 pk ≠ 0
  root : stampWord (frame msg) pk ≠ 0
  stored : Written (frame msg) post
  logs : post.logs = announceLogs (frame msg) pk

theorem install (image : msg.code = creation (args pk))
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork) (zero : msg.value = 0)
    (run : Runs 0 (frame msg) (entry msg) (.ok raw)) (clean : raw.error = none)
    (enough : raw.output = (FlatProxy.runtime (Nat.toB256 pk)).toList → 15400 ≤ raw.gasLeft) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post pk ∧
      post.gasLeft = raw.gasLeft - 15400 := by
  obtain ⟨out,w,logs⟩ := constructor_frame image fork run
  obtain ⟨post,exec,err,code,same,gas,keep⟩ :=
    deposit msg raw create fork zero run clean out.output (enough out.output)
  have final : Written (frame msg) post := fun j =>
    (sto_of_stor (congrFun same) (frame msg).currentTarget j).trans (w j)
  exact ⟨post,exec,⟨err,code,out.implementation,out.verifier,out.material,out.stamp,final,keep.trans logs⟩,gas⟩

/-- At the installed member, slot 0's fields are the model's
`Flat.Genesis.creation` at the block time, and the member's computed genesis
(for the key in its code) is the one the previous constructor stored. -/
theorem Installed.genesis (h : Installed msg post pk)
    (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0) :
    let m := member (frame msg) pk
    let now := (frame msg).benvStat.time.toNat % 2^64
    era.read (sto post msg.currentTarget) = (Genesis.creation now).era ∧
    created.read (sto post msg.currentTarget) = (Genesis.creation now).created ∧
    rootWritten.read (sto post msg.currentTarget) = 0 ∧
    m.hash.plan m.plan = planWord 1 0 lsfId pk ∧ m.head = ⟨headWord pk, 0, 1⟩ ∧ m.stamp = stampWord (frame msg) pk ∧
    Genesis.head m (Genesis.creation now) 0 = m.head ∧ Genesis.rowAt m (Genesis.creation now) 0 = some m.row ∧
    Genesis.historyRoot m (Genesis.creation now) 0 = m.hash.date 0 m.stamp now ∧
    Genesis.admitted m (Genesis.creation now) m.profile = true ∧
    (∀ g, Genesis.head m (Genesis.creation now) g = Genesis.storedHead (Genesis.storedCreation m now) g) ∧
    (∀ row, Genesis.rowAt m (Genesis.creation now) row = Genesis.storedRow (Genesis.storedCreation m now) row) ∧
    (∀ row, Genesis.historyRoot m (Genesis.creation now) row = (Genesis.storedCreation m now).dated row) := by
  intro m now
  obtain ⟨e,c,r,_⟩ := first_fields h.stored
  have mod : (Genesis.creation (frame msg).benvStat.time.toNat).era = (Genesis.creation now).era ∧
      (Genesis.creation (frame msg).benvStat.time.toNat).created = (Genesis.creation now).created :=
    ⟨rfl, (Nat.mod_mod _ _).symm⟩
  obtain ⟨p,hd,st,_,_,h0,r0,d0,a0,_,hs,rs,ds⟩ := genesis_state (pk := pk) started
  exact ⟨e.trans mod.1,c.trans mod.2,r,p,hd,st,h0,r0,d0,a0,hs,rs,ds⟩

/-- At the installed member, every query apart from slot 0 reads the initial
book of era 1's plan with the key in its code. -/
theorem Installed.bootstrap {head : Nat → Local.Group → Nat} {reads : Agile.Row → Scheme → Prop}
    (h : Installed msg post pk) (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0)
    (blank : ∀ g, head g ⟨0, []⟩ = 0) (away : ∀ r q, reads r q → Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId) :
    Rep (codec (frame msg) pk head) reads (sto post msg.currentTarget)
      (Agile.initial (firstPlan genesisId (keyOf pk))) :=
  Member.bootstrap h.stored started blank away named

end Blanc.Lift.Init.Member
