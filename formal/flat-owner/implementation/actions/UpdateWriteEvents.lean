import FlatV.UpdateWriteKey

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f ptr G pad start : Nat} {tag : B256}
    {S : List B256}

def EventDone (b : Devm) (f pad start : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (g : Nat), start ≤ g+20000 ∧ m.size=f+192+pad ∧
    Room m f managerSpace ∧ (∀ a, u.getCode a = b.getCode a) ∧ o = .returned (St u S m g)

private theorem length {n : Nat} (bound : n ≤ 192) :
    (Nat.toB256 (f+n)-Nat.toB256 f).toNat = n := by
  rw [sub_eq,toNat_toB256']
  omega

private theorem afterLog {x a hp c t e v z y : B256} {u : Devm}
    (write : s.isStatic = false) (room : Room M f managerSpace)
    (size : M.size = f+96+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 24) (gas : 10000 ≤ G) (spent : start ≤ G+8000)
    (code : ∀ a, u.getCode a = b.getCode a) :
    Reaches prog s (St u (Nat.toB256 12853 :: Nat.toB256 f :: Nat.toB256 ptr ::
      Nat.toB256 8809 :: z :: y :: x :: x :: a :: hp :: c :: t :: e :: Nat.toB256 ptr ::
      v :: tag :: S) M G) (.callNext 121 t_2269_c154) (EventDone b f pad start S) := by
  have low := room.low
  obtain ⟨m,g,cost,sz,rm,run⟩ := eventKey (b := u) (s := s) (G := G-8)
    (S := z :: y :: x :: x :: a :: hp :: c :: t :: e :: Nat.toB256 ptr :: v :: tag :: S)
    (tag := Nat.toB256 8809) room size al small high before (by wroom) (by omega)
  rw [show G = G-8+8 by omega]
  fby rx_callRet rfl run
  fpay 3200
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl sz (by omega) (by omega) rm.free (by wroom)
  fwalk 4
  fby rx_log3In (i' := f) (sz' := 192) (c := 3036) write (by onorm) (length (by decide)) sz
    (by omega) (by omega) rfl
  fwalk 8
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,m,_,?_,sz,rm,?_,rfl⟩
  omega
  exact code

private theorem installed {x a hp c t e v z y w : B256}
    (write : s.isStatic = false) (room : Room M f managerSpace)
    (size : M.size = f+96+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 24) (gas : 14000 ≤ G) (spent : start ≤ G+4000) :
    Reaches prog s (St b (Nat.toB256 (f+96) :: z :: y :: w :: x :: a :: hp :: c :: t :: e ::
      Nat.toB256 ptr :: v :: tag :: S) M G) t_221e_c154 (EventDone b f pad start S) := by
  have low := room.low
  fpay 2500
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl size (by omega) (by omega) room.free (by wroom)
  fwalk 4
  fby rx_log3In (i' := f) (sz' := 96) (c := 2268) write (by onorm) (length (by decide)) size
    (by omega) (by omega) rfl
  fwalk 7
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl size (by omega) (by omega) room.free (by wroom)
  fwalk 4
  exact afterLog write room size al small high before stack (by omega) (by omega) (fun _ => rfl)

theorem events {k q x a hp c t e v : B256}
    (write : s.isStatic = false) (room : Room M f managerSpace)
    (size : M.size = f+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 24) (gas : 20000 ≤ G) :
    Reaches prog s (St b (k :: q :: x :: a :: hp :: c :: t :: e :: Nat.toB256 ptr :: v ::
      tag :: S) M G) Edit.events (EventDone b f pad G S) := by
  have low := room.low
  have wf := room.wf
  fpay 120
  fwalk 10
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl size (by omega) (by omega) room.free (by wroom)
  fwalk 7
  rowMove size -> a1 atIndex f withSize (f+32+pad) padding pad
  fpay 80
  fwalk 6
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 3
  rowMove a2 -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fwalk 3
  fby rx_jump (fs := prog) (j := 154) (g := t_221e_c154) rfl
  rw [show Bytes.toB256 [96] + Nat.toB256 f = Nat.toB256 (f+96) by
    change Nat.toB256 96 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  refine installed write ⟨by mem_disch,?_,low,room.high⟩ a3 al small high before stack
    (by omega) (by omega)
  mem_simp
  exact room.free

end Blanc.Lift.FlatSafeOwner.Live.Update
