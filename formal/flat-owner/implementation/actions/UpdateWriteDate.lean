import FlatV.RetireGate
import FlatV.LiveRowWrite
import FlatV.LiveDigestSeal
import FlatV.Registration

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {s : Sevm} {b : Devm} {M : Mem} {f G pad start : Nat} {tag : B256}
    {S : List B256}

private def Dated (b : Devm) (f pad start value : Nat) (S : List B256) (o : Outcome) :=
  ∃ (m : Mem) (g : Nat), start ≤ g+5000 ∧ m.size=f+160+pad ∧ Room m (f+160) managerSpace ∧
    o = .returned (St b (Nat.toB256 value :: S) m g)

private theorem sealDate {value : Nat} {x y z zero : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+managerSpace))
    (size : M.size = f+160+pad) (al : M.size%32=0) (high : f ≤ 80500)
    (eq : kec (M.read (f+32) 128).1 = value) (nz : value ≠ 0)
    (stack : S.length ≤ 40) (gas : 300 ≤ G) (spent : start ≤ G+4700) :
    Reaches prog s (St b (Nat.toB256 (f+160) :: zero :: x :: y :: z :: tag :: S) M G)
      (tailAt 31 t_2974_c154) (Dated b f pad start value S) := by
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  have low := room.low
  have hi := room.high
  refine hash_value (n:=128) (F:=tailAt 49 t_2974_c154) size room.wf low
    (by omega) al room.free (by wroom) (by change 105 ≤ G; omega) ?_
  intro m word g sz wf fp cost hash _
  rw [hash,eq]
  have hb : value < 2^256 := by rw [← eq]; exact B256.toNat_lt _
  change G ≤ g+105 at cost
  fpay 52
  rename_i h left
  fwalk 8
  fby rx_branchTo_succ (g:=t_0722_c5) (by onorm; omega) rfl
  fwalk 6
  exact ⟨_,⟨m,h,by omega,sz.trans size,⟨wf,fp,by omega,by omega⟩,rfl⟩,rx_ret⟩

/-- Registration.date commits to the previous root, the new stamp and
the executing block number. Its zero-check precedes the storage write. -/
theorem date {oldRoot stamp : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (160+managerSpace)) (size : M.size = f+pad) (al : (f+pad)%32=0)
    (small : pad < 32) (high : f ≤ 80500)
    (nz : Edit.dateHash oldRoot stamp s.benvStat.number ≠ 0)
    (stack : S.length ≤ 40) (gas : 5000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size=f+160+pad ∧ Room m (f+160) managerSpace ∧
      SFunc.RunExact prog s (St b (s.benvStat.number.toB256 :: Nat.toB256 stamp ::
        Nat.toB256 oldRoot :: tag :: S) M G) t_2974_c154
        (.returned (St b (Nat.toB256 (Edit.dateHash oldRoot stamp s.benvStat.number) :: S) m g)) := by
  suffices run : Reaches prog s (St b (s.benvStat.number.toB256 :: Nat.toB256 stamp ::
      Nat.toB256 oldRoot :: tag :: S) M G) t_2974_c154
      (Dated b f pad G (Edit.dateHash oldRoot stamp s.benvStat.number) S) by
    obtain ⟨_,⟨m,g,cost,sz,rm,rfl⟩,r⟩ := run
    exact ⟨m,g,cost,sz,rm,r⟩
  have push := fork.rules_push0
  have low := room.low
  have wf := room.wf
  fpay 80
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl size al (by omega) room.free (by wroom)
  fwalk 4
  rowMove size -> a atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 5
  rowMove a -> c atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fwalk 5
  rowMove c -> d atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 80
  fwalk 5
  rowMove d -> h atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 60
  fwalk 4
  rw [show Bytes.toB256 [160] + Nat.toB256 f = Nat.toB256 (f+160) by
    change Nat.toB256 160 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  refine sealDate fork ⟨by mem_disch,?_,low,room.high⟩ h (by omega) high ?_ nz stack (by omega) (by omega)
  · mem_simp
    exact room.free
  · onorm
    simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,Nat.add_assoc,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,Edit.dateHash]

end Blanc.Lift.FlatSafeOwner.Live.Update
