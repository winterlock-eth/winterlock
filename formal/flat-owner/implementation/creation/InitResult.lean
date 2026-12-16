import FlatV.InitMember

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (extHash)
open _root_.Blanc.Lift.FlatSafeOwner.Init (settlement)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s : Sevm} {b d : Devm} {msg : Msg} {post : Devm} {pk : Nat}

/-- No hypothesis about the returned code, the writes, the initial storage
or the gas remaining in the constructor. A successful zero-value creation
with the specified image installs the member. -/
theorem deployed (image : msg.code = creation (args pk))
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (success : processCreateMessage msg = .ok post) (clean : post.error = none) :
    Installed msg post pk := by
  obtain ⟨_,run,err,gas⟩ := settlement msg post create fork zero success clean
  obtain ⟨_,exec,result,_⟩ := install image create fork zero run err (gas _)
  rw [success] at exec
  cases exec
  exact result

/-- The constructor requires the implementation's code hash: every
successful constructor run saw `FLAT_SAFE_OWNER_RUNTIME` at the
implementation address. -/
theorem checked (image : s.code = creation (args pk)) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d)) :
    extHash b FlatProxy.implementation.toAdr = Nat.toB256 runtimeHash := by
  obtain ⟨_,_,dec,q⟩ := dispatch image fresh fork run
  obtain ⟨m,_,rfl,wf,data,low⟩ := decode (abi pk) dec
  have free : _root_.Blanc.Lift.FlatSafeOwner.mword m 64 = Nat.toB256 192 := by
    have := (abi pk).free
    unfold _root_.Blanc.Lift.FlatSafeOwner.mword Mem.read at this ⊢
    rw [data]
    exact this
  exact (check wf free low q).1

/-- Refusal: when the implementation's code hash differs from
`FLAT_SAFE_OWNER_RUNTIME` (including no code there), the constructor has no
successful run, and the creation message installs no member. -/
theorem refuses (image : s.code = creation (args pk)) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork)
    (other : extHash b FlatProxy.implementation.toAdr ≠ Nat.toB256 runtimeHash)
    (run : Exec 0 s b (.ok d)) : False :=
  other (checked image fresh fork run)

theorem refuses_message (image : msg.code = creation (args pk))
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork) (zero : msg.value = 0)
    (other : extHash (entry msg) FlatProxy.implementation.toAdr ≠ Nat.toB256 runtimeHash) :
    ¬ (processCreateMessage msg = .ok post ∧ post.error = none) :=
  fun ⟨success,clean⟩ => other (deployed image create fork zero success clean).implementation

end Blanc.Lift.Init.Member
