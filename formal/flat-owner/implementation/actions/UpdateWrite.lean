import FlatV.UpdateWriteEvents
import FlatV.UpdateWriteLocate
import FlatV.BuildAdvanceErase
import FlatV.EditTransfer

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp ptr G pad : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem writeRun {y a c t e dest : B256} {oldRoot stamp : Nat} (fork : CoveredFork s.benvStat.fork)
    (writable : s.isStatic = false) (room : Room M f (288+managerSpace))
    (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 80000) (aligned : M.size%32=0) (af : (f+pad)%32=0)
    (small : pad < 32) (headHi : hp+96 ≤ f) (outside : ptr+192 ≤ f)
    (nz : dateHash oldRoot stamp s.benvStat.number ≠ 0)
    (stack : S.length ≤ 24) (gas : 300000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp :: c :: t :: e :: Nat.toB256 oldRoot ::
      Nat.toB256 ptr :: dest :: tag :: S) M G) t_20f0_c143
      (EventDone b (f+128+160) pad (G-250000) S) := by
  refine locate fork room lo hi high aligned af small headHi stack (by omega) ?_
  intro u m h k code size free cost
  have al : m.size%32=0 := by omega
  refine fields fork writable (by omega) (by omega) al (by wroom) (by omega) ?_
  intro v g next paid
  refine tags fork writable (by omega) (by omega) al (by wroom) (by omega) ?_
  intro d l last left
  obtain ⟨_,⟨post,N,a1,spent,sz,rm,same,rfl⟩,run⟩ := events (b := d)
    (k := k) (q := Nat.toB256 f) (stamp := stamp) (oldRoot := oldRoot) (a := a) (hp := Nat.toB256 hp)
    (c := c) (t := t) (e := e) (ptr := ptr) (v := dest) (tag := tag) (G := l)
    fork writable free size (by omega) small (by omega) (by omega) nz stack (by omega)
  exact ⟨_,⟨post,N,a1,by omega,sz,rm,fun z =>
    (same z).trans ((last z).trans ((next z).trans (code z))),rfl⟩,run⟩

/-- Both edit and reset use this writer. The exact walk proves the gas,
code and memory facts, and the same run gives the row storage refinement. -/
theorem write {y a c t e j : B256} {target stamp epoch oldRoot : Nat} {fields : Nat → Nat}
    (fork : CoveredFork s.benvStat.fork) (writable : s.isStatic = false)
    (room : Room M f (288+managerSpace))
    (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 80000) (aligned : M.size%32=0) (af : (f+pad)%32=0) (small : pad < 32)
    (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f) (size : target < 2^128)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (headLo : 128 ≤ hp) (headHi : hp+96 ≤ f)
    (headEpoch : mword M (hp+32) = Nat.toB256 epoch) (epochBound : epoch < 2^64)
    (nz : dateHash oldRoot stamp s.benvStat.number ≠ 0)
    (stack : S.length ≤ 20) (gas : 300000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+300000 ∧ m.size=f+128+160+192+pad ∧
      Room m (f+128+160) managerSpace ∧ (∀ a, u.getCode a=b.getCode a) ∧
      DatedFields s b u target fields stamp epoch oldRoot ∧
      SFunc.RunExact prog s (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp ::
        c :: t :: e :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: j :: S) M G)
        t_20f0_c143 (.returned (St u (j :: S) m g)) := by
  obtain ⟨_,⟨u,m,g,cost,sz,rm,code,rfl⟩,run⟩ := writeRun (b := b) (stamp := stamp) (oldRoot := oldRoot)
    (y := y) (a := a) (c := c) (t := t) (e := e) (dest := Nat.toB256 target)
    (tag := tag) (S := j :: S) fork writable room lo hi high aligned af small headHi outside nz
    (by wroom) gas
  obtain ⟨stored,_⟩ := installFields fork room lower outside size key fits bounds stampBound
    headLo headHi headEpoch epochBound (_root_.Blanc.Lift.Init.Member.erase_exact run).cut
  refine ⟨u,m,g,by omega,sz,rm,code,?_,run⟩
  exact stored.transport rfl

end Blanc.Lift.FlatSafeOwner.Live.Update
