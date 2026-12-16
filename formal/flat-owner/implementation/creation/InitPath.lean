import FlatV.InitAnnounce
import FlatV.InitReturn

/-! The constructor from PC zero of the creation image: dispatch, argument
decoding, the implementation's code-hash check, `_announce` and the return of
the 77-byte member code. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword extHash)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s : Sevm} {b d : Devm} {pk : Nat}

/-- Everything a successful constructor run fixes: both code hashes it
checks, the one storage word, the four events and the returned code. -/
structure Constructed (s : Sevm) (b d : Devm) (pk : Nat) : Prop where
  implementation : extHash b FlatProxy.implementation.toAdr = Nat.toB256 runtimeHash
  verifier : extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash
  material : Nat.toB256 pk ≠ 0
  stamp : stampWord s pk ≠ 0
  storage : ∀ k, sto d s.currentTarget k =
    if k % 2^256 = 0 then s.benvStat.time.toNat % 2^64 * 2^64 else sto b s.currentTarget k
  logs : d.logs = b.logs ++ announceLogs s pk
  output : d.output = (FlatProxy.runtime (Nat.toB256 pk)).toList

theorem path (image : s.code = creation (args pk)) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : sto b s.currentTarget 0 = 0)
    (run : Exec 0 s b (.ok d)) : Constructed s b d pk := by
  obtain ⟨_,_,dec,q⟩ := dispatch image fresh fork run
  obtain ⟨m,_,rfl,wf,data,low⟩ := decode (abi pk) dec
  have free : mword m 64 = Nat.toB256 192 := by
    have := (abi pk).free
    unfold mword Mem.read at this ⊢
    rw [data]
    exact this
  obtain ⟨hash,c,m1,_,u,st,lg,first,ann,q⟩ := check wf free low q
  have same := sto_state st
  obtain ⟨nz,found,nzs,c2,m2,_,rfl,room,stored,emitted⟩ :=
    announce fork (constant image) first (by rw [same]; exact zero) ann
  obtain ⟨kept,logs,out⟩ := proxy_return room q
  have code : extHash c (Nat.toB256 verifier).toAdr = extHash b (Nat.toB256 verifier).toAdr := by
    unfold extHash Devm.getCode Devm.getAcct
    rw [st]
  rw [code] at found
  refine ⟨hash,found,nz,nzs,fun k => ?_,?_,out⟩
  · rw [sto_of_stor (congrFun kept),stored,same]
  · rw [logs,emitted,lg]

end Blanc.Lift.Init.Member
