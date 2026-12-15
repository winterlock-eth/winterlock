import FlatV.LiveRowWrite
import FlatV.UpdateFactFinish
import FlatV.EditFact

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b : Devm} {M : Mem} {f j G pad n start : Nat} {tag : B256}
    {S : List B256}

private def Bound (b : Devm) (M : Mem) (f pad n start value : Nat) (S : List B256) (o : Outcome) :=
  ∃ (m : Mem) (g : Nat), start ≤ g+5000 ∧ m.size=f+192+pad ∧ Room m (f+192) n ∧
    Keeps M m f ∧ o = .returned (St b (Nat.toB256 value :: S) m g)

private theorem sealBind {value : Nat} {x y zero : B256} {N : Mem}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (size : M.size = f+192+pad) (al : M.size%32=0) (high : f ≤ 81500)
    (keep : Keeps N M f) (eq : kec (M.read (f+32) 160).1 = value) (nz : value ≠ 0)
    (stack : S.length ≤ 32) (gas : 300 ≤ G) (spent : start ≤ G+4700) :
    Reaches prog s (St b (Nat.toB256 (f+192) :: zero :: x :: y :: tag :: S) M G)
      t_180f_c158 (Bound b N f pad n start value S) := by
  obtain ⟨m,g,cost,sz,rm,k,run⟩ := factFinish (n := 160) (b := b) (tag := tag)
    (zero := zero) (x := x) (y := y) fork room size al (by omega) (by decide)
    (by rw [eq]; exact nz) stack gas
  rw [eq] at run
  exact ⟨_,⟨m,g,by omega,sz.trans size,rm,keep.thenKeep k le_rfl,rfl⟩,run⟩

theorem bind {prior context authority extra : Nat}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (size : M.size = f+pad) (al : M.size%32=0) (small : pad < 32)
    (high : f ≤ 81500) (before : j+96 ≤ f)
    (ctx : mword M j = Nat.toB256 context) (auth : mword M (j+32) = Nat.toB256 authority)
    (acc : mword M (j+64) = Nat.toB256 extra)
    (nz : bindHash prior context authority extra ≠ 0)
    (stack : S.length ≤ 32) (gas : 5000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size=f+192+pad ∧ Room m (f+192) n ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 j :: Nat.toB256 prior :: tag :: S) M G) t_2819_c153
        (.returned (St b (Nat.toB256 (bindHash prior context authority extra) :: S) m g)) := by
  suffices run : Reaches prog s (St b (Nat.toB256 j :: Nat.toB256 prior :: tag :: S) M G) t_2819_c153
      (Bound b M f pad n G (bindHash prior context authority extra) S) by
    obtain ⟨_,⟨m,g,cost,sz,rm,k,rfl⟩,r⟩ := run
    exact ⟨m,g,cost,sz,rm,k,r⟩
  have push := fork.rules_push0
  have wf := room.wf
  have low := room.low
  unfold mword at ctx auth acc
  fpay 80
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 8
  rowMove size -> a atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 5
  rowMove a -> c atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 context) (i' := j) (by onorm) c (by omega) (by omega)
    (by mem_simp; exact ctx) (by wroom)
  fwalk 3
  rowMove c -> d atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 80
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 authority) (i' := j+32) (by onorm) d (by omega) (by omega)
    (by mem_simp; exact auth) (by wroom)
  fwalk 3
  rowMove d -> e atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 80
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 extra) (i' := j+64) (by onorm) e (by omega) (by omega)
    (by mem_simp; exact acc) (by wroom)
  fwalk 3
  rowMove e -> h atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 60
  fwalk 5
  fby rx_jump (fs := prog) (j := 158) (g := t_180f_c158) rfl
  rw [show Bytes.toB256 [192] + Nat.toB256 f = Nat.toB256 (f+192) by
    change Nat.toB256 192 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  refine sealBind fork ⟨by mem_disch,?_,low,room.high⟩ h (by omega) high ?_ ?_ nz stack (by omega) (by omega)
  · mem_simp
    exact room.free
  · intro j l u
    unfold mword
    mem_simp
  · onorm
    simp (disch := mem_disch) only [read160,read_write_word,read_write_disj,Nat.add_assoc,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,bindHash]

end Blanc.Lift.FlatSafeOwner.Live.Update
