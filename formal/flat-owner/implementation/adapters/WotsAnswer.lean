import FlatV.WotsChild
import FlatV.WotsReply

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G n : Nat}
    {p : Profile} {key digest index height : Nat} {sig : Bytes}

def tags := [Nat.toB256 75,Nat.toB256 0x4cb63b89]

def Returned (b : Devm) (o : Outcome) : Prop :=
  ∃ (d : Devm) (m : Mem) (g : Nat), d.error = b.error ∧ 320 ≤ m.size ∧ m.size%32=0 ∧
    Mem.Wf m ∧ FlatSafeOwner.mword m 64 = Nat.toB256 288 ∧
    o = .returned (St d [Nat.toB256 1,Nat.toB256 0x4cb63b89] m (g+47))

theorem answer (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (canon : Canonical s p key digest index height sig) (digestBound : digest < 2^256)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true)
    (image : b.state.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (gas : 200027 ≤ G) (bound : G < 2^256)
    (aligned : M.size % 32 = 0) (inside : 256+n ≤ M.size) (outside : 320 ≤ M.size)
    (count : 256+n < 2^256) (wf : Mem.Wf M) (free : FlatSafeOwner.mword M 64 = Nat.toB256 256)
    (wire : (M.read 256 n).1 = verifierInput (cdw s 292) index digest (sig.drop 64)) :
    Forward.Reaches prog s (St b (Nat.toB256 (256+n) :: Nat.toB256 0x1a926dff ::
      Nat.toB256 p.dependency :: Nat.toB256 (cdw s 260) :: Nat.toB256 (cdw s 292) ::
      Nat.toB256 (cdw s 260) :: Nat.toB256 0 :: (args s ++ tags)) M G) t_01b0_c7 (Returned b) := by
  rw [show G = G-27+27 by omega]
  refine call fork depth canon digestBound ok image ordinary (by omega) (by omega)
    (by simp [args,tags]) aligned inside (by omega) count free wire ?_
  intro u data err left enough
  let m := (M.extends [(256,n),(256,32)]).write 256 (toU8 (be 32 (cdw s 260)))
  have size : m.size = M.size := by
    refine (Mem.size_write_of_size (len := 32) (n := M.size) ?_ aligned
      (by rw [toU8_length,be_length])).trans (memExtSize_of_le aligned (by omega))
    exact memExtsSize_two (j := 256) (t := 32) aligned inside (by omega)
  have wf' : Mem.Wf m := by unfold m; mem_disch
  have fp : FlatSafeOwner.mword m 64 = Nat.toB256 256 := by
    unfold m FlatSafeOwner.mword
    rw [← toBytes_toB256]
    mem_simp
    exact free
  have word : FlatSafeOwner.mword m 256 = Nat.toB256 (cdw s 260) := by
    unfold m FlatSafeOwner.mword
    rw [← toBytes_toB256]
    mem_simp
  obtain ⟨m',size',wf'',fp',r⟩ := reply (G := u.gasLeft-22-181)
    (x := Nat.toB256 (256+n)) (y := Nat.toB256 0x1a926dff) (z := Nat.toB256 p.dependency)
    (a := Nat.toB256 (cdw s 292)) (c := Nat.toB256 (cdw s 260)) (d := Nat.toB256 0)
    (tag := Nat.toB256 75) (S := [Nat.toB256 0x4cb63b89]) fork
    (by omega) (by omega) wf' fp word data (by decide)
  rw [Nat.sub_add_cancel (by omega : 181 ≤ u.gasLeft-22)] at r
  refine ⟨_,⟨u,m',u.gasLeft-22-181-47,err,by omega,by omega,wf'',fp',?_⟩,r⟩
  rw [Nat.sub_add_cancel (by omega : 47 ≤ u.gasLeft-22-181)]

end Blanc.Lift.D6Profile.Live
