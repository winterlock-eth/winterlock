import FlatV.RetireStores
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem Effect.transport {u v : Devm} {slot : Nat}
    (hu : u.getStor = b.getStor) (hv : v.getStor = d.getStor)
    (e : Effect s u v slot) : Effect s b d slot := by
  have left := sto_of_stor (congrFun hu) s.currentTarget
  have right := sto_of_stor (congrFun hv) s.currentTarget
  rcases e with ⟨hb,hd,hn,hc,hp,ho⟩
  simp only [epochOf, left, right] at hb hd hn hc hp ho
  exact ⟨hb,hd,hn,hc,hp,ho⟩

theorem increment {x : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: tag :: S) M G) t_33d9_c117 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (x % 2^64 + 1) :: S) M g ∧ x % 2^64 + 1 < 2^64 := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  onorm at h eq
  cases eq
  refine ⟨g,?_,?_⟩
  · have eq' : 1 + x % 2^256 % 2^64 = x % 2^64 + 1 := by omega
    rw [← eq']
    rfl
  · simp only [Nat.reducePow]
    omega

private theorem lo64 (x : Nat) : 18446744073709551615 &&& x = x % 2^64 := by
  rw [Nat.and_comm, and_64]

private theorem lowWord (x : Nat) :
    x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 % 2^64 = x % 2^64 := by omega

theorem commitHead {a : Nat} (ha : a < 2^128) (free : Space M managerSpace) {l ptr z t : B256} {group : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S) M G)
      t_1125_c57 (.done (.returned d))) :
    Effect s b d (headSlot (sto b s.currentTarget 0 % 2^64) (group % 2^64)) ∧ Manager s d (Nat.toB256 a) ∧
      d.logs = b.logs ++ [groupRetiredLog s (group % 2^64)
        (epochOf s d (headSlot (sto b s.currentTarget 0 % 2^64) (group % 2^64)))] := by
  have hS := fork.shanghaiOnwards
  have p := run
  clear run
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch, lo64, lowWord, List.set, Fin.val_zero, Fin.val_one] at p
  obtain ⟨_,_,inc,p⟩ := enter (k := 117) (by decide) rfl p
  obtain ⟨_,rfl,h⟩ := increment inc
  clear inc
  simp only [Nat.mod_mod] at h p
  let k := headSlot (sto b s.currentTarget 0 % 2^64) (group % 2^64)
  let u := afterSload s (afterSload s b (Nat.toB256 0)) (Nat.toB256 (k+1))
  have same : u.getStor = b.getStor := by
    funext addr
    simp only [u, afterSload_getStor]
  have e : epochOf s u k = epochOf s b k := by
    unfold epochOf
    rw [sto_of_stor (congrFun same)]
  suffices q : Effect s u d k ∧ Manager s d (Nat.toB256 a) ∧
      d.logs = u.logs ++ [groupRetiredLog s (group % 2^64) (epochOf s d k)] by
    refine ⟨q.1.transport same rfl,q.2.1,?_⟩
    simpa only [u,afterSload_logs] using q.2.2
  refine' finish ha ?_ (l := l) (ptr := ptr) (z := z) (t := t) (S := S)
    (group := group) (k := k) fork (by rw [e]; exact h) ?_
  rotate_left 3
  · rw [e]
    exact p
  · obtain ⟨f,wf,fp,lo,hi⟩ := free
    refine ⟨f,by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp
end Blanc.Lift.FlatSafeOwner
