import Flat.Reconcile.Bounded
import FlatV.ResetFront
import FlatV.EditRows

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {s : Sevm} {b d : Devm} {M : Mem} {i G : Nat} {tag flag : B256} {S : List B256}

private theorem passed
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_0ba9_c12 (.done (.returned d))) :
    flag = 0 ∧ ∃ gas, SFunc.RunCut prog s [] (St b S M gas) t_0be0_c12 (.done (.returned d)) := by
  ow at p
  obr p with ok
  exact ⟨eqCheck_ne_zero ok,_,p⟩

private theorem needReusable
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_0b86_c11 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact (passed p).1

private theorem carry {m : Mem} {free : Nat}
    (room : Room M free 190000) (issuer : IssuerAt s b M i free)
    (key : KeyFrame M (i+128) (issuerKey s b)) (wf : Mem.Wf m) (data : m.data = M.data) :
    Room m free 190000 ∧ IssuerAt s b m i free ∧ KeyFrame m (i+128) (issuerKey s b) := by
  have keep : Keeps M m free := by
    intro j l h
    unfold mword Mem.read
    rw [data]
  refine ⟨⟨wf,?_,room.low,room.high⟩,issuer.move keep le_rfl,key.transport keep issuer.high⟩
  unfold Mem.read
  rw [data]
  exact room.free

private theorem carry2 {free : Nat}
    (room : Room M free 190000) (issuer : IssuerAt s b M i free)
    (key : KeyFrame M (i+128) (issuerKey s b)) (x y : Nat) :
    let m := ((M.read x 32).2.read y 32).2
    Room m free 190000 ∧ IssuerAt s b m i free ∧ KeyFrame m (i+128) (issuerKey s b) := by
  simp only [read_snd]
  exact carry room issuer key ((room.wf.extend _ _).extend _ _) rfl

private theorem carry4 {free : Nat}
    (room : Room M free 190000) (issuer : IssuerAt s b M i free)
    (key : KeyFrame M (i+128) (issuerKey s b)) (x y z w : Nat) :
    let m := ((((M.read x 32).2.read y 32).2.read z 32).2.read w 32).2
    Room m free 190000 ∧ IssuerAt s b m i free ∧ KeyFrame m (i+128) (issuerKey s b) := by
  obtain ⟨rm,iss,k⟩ := carry2 room issuer key x y
  exact carry2 rm iss k z w

private theorem different {origin : Devm} {free : Nat}
    (room : Room M free 190000) (issuer : IssuerAt s origin M i free)
    (key : KeyFrame M (i+128) (issuerKey s origin))
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 i :: (args s ++ tag :: S)) M G)
      t_0b8c_c11 (.done (.returned d))) :
    ((lookup s origin 4).id ≠ cdw s 100 ∨ (lookup s origin 4).material ≠ cdw s 132) ∧
    ∃ m gas, (Room m free 190000 ∧ IssuerAt s origin m i free ∧ KeyFrame m (i+128) (issuerKey s origin)) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) m gas) t_0be0_c12 (.done (.returned d)) := by
  have wf := room.wf
  have hi := room.high
  have bound := issuer.high
  have ptr := issuer.ptr
  have id := key.id
  have mat := key.material
  unfold mword at ptr id mat
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obrto p with diff
  · ow at p
    obr p with ok
    have ne := eqCheck_eq_zero (eqCheck_ne_zero ok)
    refine ⟨.inr ?_,_,_,?_,p⟩
    · onorm at ne
      simp only [read_snd,read_extend,ptr] at ne
      onorm at ne
      rw [Nat.add_comm 32 (i+128),mat] at ne
      intro eq
      exact ne (congrArg Nat.toB256 eq.symm)
    exact carry4 room issuer key _ _ _ _
  obtain ⟨ne,_,p⟩ := passed p
  have ne := eqCheck_eq_zero ne
  refine ⟨.inl ?_,_,_,?_,p⟩
  · onorm at ne
    simp only [read_snd,read_extend,ptr] at ne
    onorm at ne
    rw [id] at ne
    intro eq
    exact ne (congrArg Nat.toB256 eq.symm)
  exact carry2 room issuer key _ _

/-- The non-increasing branch reverts before subtraction. After both
uint64 width checks the low word of the difference is the natural step. -/
private theorem checkEra (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) M G)
      t_0ad3_c71 (.done (.returned d))) :
    Flat.Reconcile.Bounded.Step (sto b s.currentTarget 0 % 2^64) (cdw s 36) ∧
    ∃ gas, SFunc.RunCut prog s [] (St (afterSload s (afterSload s b 0) 0)
      (Nat.toB256 i :: (args s ++ tag :: S)) M gas) t_0b62_c10 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  onorm at p
  obtain ⟨_,p,size⟩ := enrollmentRead (k := 68) rfl enrollmentArg64 p
  ow at p
  obrto p with era
  swap
  · ow at p
    obr p with ok
    exact (era (eqCheck_ne_zero ok)).elim
  ow at p
  onorm at p
  obtain ⟨_,p,_⟩ := enrollmentRead (k := 68) rfl enrollmentArg64 p
  ow at p
  obr p with ok
  have limit := eqCheck_ne_zero ok
  onorm at era limit
  simp only [mask64] at era limit
  change cdw s 36 < 2^64 at size
  exact ⟨⟨by omega,size,by omega⟩,_,p⟩

/-- Successful resets select a later era, a reusable profile and new key
material. The manager path can leave the allocator above the issuer row. -/
theorem guard (fork : CoveredFork s.benvStat.fork)
    (frame : ∃ free, Room M free 190000 ∧ IssuerAt s b M i free ∧ KeyFrame M (i+128) (issuerKey s b))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) M G)
      t_0ad3_c71 (.done (.returned d))) :
    Flat.Reconcile.Bounded.Step (sto b s.currentTarget 0 % 2^64) (cdw s 36) ∧ cdw s 132 ≠ 0 ∧
    sto b s.currentTarget (mapSlot (cdw s 100) 4 + 5) % 256 = 0 ∧
    ((lookup s b 4).id ≠ cdw s 100 ∨ (lookup s b 4).material ≠ cdw s 132) ∧
    ∃ u m gas, u.getStor = b.getStor ∧ u.logs = b.logs ∧
      (∃ free, Room m free 190000 ∧ IssuerAt s b m i free ∧ KeyFrame m (i+128) (issuerKey s b)) ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 i :: (args s ++ tag :: S)) m gas)
        t_0be0_c12 (.done (.returned d)) := by
  obtain ⟨free,room,issuer,key⟩ := frame
  have hS := fork.shanghaiOnwards
  obtain ⟨step,_,p⟩ := checkEra fork p
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obrto p with mat
  swap
  · exact (mat (needReusable p)).elim
  ow at p
  okec at p
  ow at p
  obrto p with bits
  swap
  · exact (bits (passed p).1).elim
  onorm at mat bits p
  simp only [scratch] at bits p
  rw [mask8,Nat.add_comm 5] at bits
  refine ⟨step,mat,by omega,?_⟩
  have wf := room.wf
  have keep : Keeps M (((M.write 0 (Nat.toB256 (cdw s 100)).toBytes).write 32
      (Nat.toB256 4).toBytes).extend 0 64) free := by
    intro j l h
    unfold mword
    mem_simp
  have start := issuer.move keep le_rfl
  have key' := key.transport keep issuer.high
  obtain ⟨diff,m,gas,frame,p⟩ := different (by
    refine ⟨by mem_disch,?_,room.low,room.high⟩
    mem_simp
    exact room.free) start key' p
  refine ⟨diff,_,m,gas,?_,by simp only [afterSload_logs],⟨free,frame⟩,p⟩
  funext addr
  simp only [afterSload_getStor]

end Blanc.Lift.FlatSafeOwner.Reset
