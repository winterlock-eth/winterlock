import FlatV.UpdateWriteKey
import FlatV.UpdateWriteDate
import FlatV.LiveCommitManager
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {s : Sevm} {b : Devm} {M : Mem} {f ptr G pad start : Nat} {tag : B256}
    {S : List B256}

def EventDone (b : Devm) (f pad start : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (g : Nat), start ≤ g+50000 ∧ m.size=f+192+pad ∧
    Room m f managerSpace ∧ (∀ a, u.getCode a = b.getCode a) ∧ o = .returned (St u S m g)

private theorem length {n : Nat} (bound : n ≤ 192) :
    (Nat.toB256 (f+n)-Nat.toB256 f).toNat = n := by
  rw [sub_eq,toNat_toB256']
  omega

private theorem afterLog {x a hp c t e r v z y : B256} {u : Devm}
    (write : s.isStatic = false) (room : Room M f managerSpace)
    (size : M.size = f+128+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 24) (gas : 10000 ≤ G) (spent : start ≤ G+40000)
    (code : ∀ a, u.getCode a = b.getCode a) :
    Reaches prog s (St u (Nat.toB256 13218 :: Nat.toB256 f :: Nat.toB256 ptr ::
      Nat.toB256 9069 :: z :: y :: x :: x :: a :: hp :: c :: t :: e :: r :: Nat.toB256 ptr ::
      v :: tag :: S) M G) (.callNext 124 t_236d_c143) (EventDone b f pad start S) := by
  have low := room.low
  obtain ⟨m,g,cost,sz,rm,run⟩ := eventKey (b := u) (s := s) (G := G-8)
    (S := z :: y :: x :: x :: a :: hp :: c :: t :: e :: r :: Nat.toB256 ptr :: v :: tag :: S)
    (tag := Nat.toB256 9069) room size al small high before (by wroom) (by omega)
  rw [show G = G-8+8 by omega]
  fby rx_callRet rfl run
  fpay 3200
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl sz (by omega) (by omega) rm.free (by wroom)
  fwalk 4
  fby rx_log3In (i' := f) (sz' := 192) (c := 3036) write (by onorm) (length (by decide)) sz
    (by omega) (by omega) rfl
  fwalk 9
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,m,_,?_,sz,rm,?_,rfl⟩
  omega
  exact code

private theorem installed {x a hp c t e r v : B256} {u : Devm}
    (write : s.isStatic = false) (room : Room M f managerSpace)
    (size : M.size = f+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 24) (gas : 18000 ≤ G) (spent : start ≤ G+32000)
    (code : ∀ a, u.getCode a = b.getCode a) :
    Reaches prog s (St u (Nat.toB256 64 :: Nat.toB256 32 :: x :: a :: hp :: c :: t :: e ::
      r :: Nat.toB256 ptr :: v :: tag :: S) M G) (tailAt 22 t_22bb_c143) (EventDone b f pad start S) := by
  have low := room.low
  have wf := room.wf
  fpay 80
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl size al (by omega) room.free (by wroom)
  fwalk 2
  rowMove size -> a1 atIndex f withSize (f+32+pad) padding pad
  fpay 80
  fwalk 5
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 4
  rowMove a2 -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fby rx_number (by wroom)
  fwalk 3
  rowMove a3 -> a4 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 2800
  fwalk 9
  rw [show Bytes.toB256 [128] + Nat.toB256 f = Nat.toB256 (f+128) by
    change Nat.toB256 128 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl a4 (by omega) (by omega)
    (by mem_simp; exact room.free) (by wroom)
  fwalk 4
  fby rx_log3In (i' := f) (sz' := 128) (c := 2524) write (by onorm) (length (by decide)) a4
    (by omega) (by omega) rfl
  fwalk 7
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl a4 (by omega) (by omega)
    (by mem_simp; exact room.free) (by wroom)
  fwalk 4
  refine afterLog write ⟨by mem_disch,?_,low,room.high⟩ a4 al small high before stack
    (by omega) (by omega) code
  mem_simp
  exact room.free

/-- After the row, hash the prior root with the new stamp and NUMBER,
store the result in mapping slot 7, then emit Installed and Written. -/
theorem events {k q a hp c t e v : B256} {stamp oldRoot : Nat}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (160+managerSpace))
    (size : M.size = f+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 80500) (before : ptr+192 ≤ f)
    (nz : Edit.dateHash oldRoot stamp s.benvStat.number ≠ 0)
    (stack : S.length ≤ 24) (gas : 50000 ≤ G) :
    Reaches prog s (St b (k :: q :: Nat.toB256 stamp :: a :: hp :: c :: t :: e ::
      Nat.toB256 oldRoot :: Nat.toB256 ptr :: v :: tag :: S) M G)
      Edit.events (EventDone b (f+160) pad G S) := by
  have push := fork.rules_push0
  obtain ⟨m,g,cost,sz,rm,run⟩ := date (b := b) (G := G-29) (tag := Nat.toB256 8891)
    (S := Nat.toB256 stamp :: a :: hp :: c :: t :: e :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: v :: tag :: S)
    fork room size al small high nz (by wroom) (by omega)
  rw [show G = G-29+29 by omega]
  fwalk 6
  fby rx_number (by wroom)
  fwalk 1
  fby rx_callRet (fs:=prog) (j:=154) rfl run
  have low := rm.low
  have wf := rm.wf
  have aligned : (f+160+pad)%32=0 := by omega
  fpay 120
  fwalk 7
  fby rx_mstoreN (i' := 0) (c := 3) rfl sz
    (by rw [memExtSize_of_le aligned (by omega),Nat.sub_self]) rfl
  fwalk 4
  fby rx_mstoreN (i' := 32) (c := 3) rfl ((scratchSize0 (by omega)).trans sz)
    (by rw [memExtSize_of_le aligned (by omega),Nat.sub_self]) rfl
  fwalk 4
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) rfl rfl
    ((scratchSize32 (by omega)).trans sz) aligned (by omega) rfl rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine installed write ⟨by mem_disch,?_,low,rm.high⟩ ((scratchSize32 (by omega)).trans sz)
    aligned small (by omega) (by omega) stack (by omega) (by omega) (code_store s b _ _)
  mem_simp
  exact rm.free

end Blanc.Lift.FlatSafeOwner.Live.Update
