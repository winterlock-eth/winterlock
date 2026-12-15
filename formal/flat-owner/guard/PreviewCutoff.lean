import FlatV.PreviewLink

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}
    {l : Guard.Link}

private theorem compare {flag : B256} {height key limit : Guard.Word}
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 limit.val :: Nat.toB256 0 ::
      Nat.toB256 height.val :: Nat.toB256 key.val :: tag :: S) M G) t_0957_c36 (.done (.returned d))) :
    ∃ (x : B256) (gas : Nat), d = St b (x :: S) M gas ∧
      (x ≠ 0 → limit = 0 ∨ height.val < limit.val) := by
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    refine ⟨_,_,rfl,fun x => Or.inr ?_⟩
    onorm at x
    have := height.isLt
    have := limit.isLt
    omega
  · ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    refine ⟨_,_,rfl,fun _ => Or.inl (Fin.ext ?_)⟩
    onorm at h
    have := limit.isLt
    change limit.val = 0
    omega

private theorem overwritten {key : Nat} (wf : Mem.Wf M) :
    kec (((((M.write 0 (Nat.toB256 key).toBytes).write 32 (Nat.toB256 1).toBytes).extend 0 64).write 32
        (Nat.toB256 0).toBytes).read 0 64).1 = mapSlot key 0 := by
  mem_simp
  rw [← toU8_append,kec_toU8,mapSlot]

theorem permitFact {height key : Guard.Word} (fork : CoveredFork s.benvStat.fork)
    (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (run : SFunc.Run prog s (St b (Nat.toB256 height.val :: Nat.toB256 key.val :: tag :: S) M G)
      t_0935_c36 (.returned d)) :
    ∃ (u : Devm) (flag : B256) (m : Mem) (gas : Nat), d = St u (flag :: S) m gas ∧
      u.state = b.state ∧ Room m (f+96) n ∧ Frame m f l ∧
      (flag ≠ 0 → permissions s b key = true ∧ Guard.timely (permissions s b) height key = true) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,_,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  let limit : Guard.Word := ⟨sto b s.currentTarget (mapSlot key.val 1),sto_lt ..⟩
  obtain ⟨ctx,auth,acc⟩ := words
  obrto p with h
  · onorm at h p
    simp only [scratch,mask8,read_snd,overwritten wf] at h p
    obtain ⟨_,_,rfl,cmp⟩ := compare (height:=height) (key:=key) (limit:=limit) p
    refine ⟨_,_,_,_,rfl,?_,?_,?_,fun x => ⟨decide_eq_true ?_,decide_eq_true (cmp x)⟩⟩
    · simp only [loadState]
    · refine ⟨by mem_disch,?_,by omega,hi⟩
      mem_simp
      exact fp
    · constructor <;> unfold mword <;> mem_simp
      · exact ctx
      · exact auth
      · exact acc
    · change sto b s.currentTarget (mapSlot key.val 0) % 256 ≠ 0
      omega
  · have zero := eqCheck_ne_zero h
    onorm at p zero
    simp only [scratch,mask8,read_snd,overwritten wf] at p zero
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    refine ⟨_,_,_,_,rfl,?_,?_,?_,fun x => (x (by onorm;omega)).elim⟩
    · simp only [loadState]
    · refine ⟨by mem_disch,?_,by omega,hi⟩
      mem_simp
      exact fp
    · constructor <;> unfold mword <;> mem_simp
      · exact ctx
      · exact auth
      · exact acc

end Blanc.Lift.FlatTransactionGuard
