import FlatV.UpdateWrite
import FlatV.UpdateWriteDomain
import FlatV.UpdateWriteRegister
import FlatV.UpdateAdvance

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f ptr G pad target oldRoot prior auth extra : Nat}
    {fields : Nat → Nat} {tag j : B256} {S : List B256}

def stamp (s : Sevm) (target : Nat) (fields w v : Nat → Nat) (prior auth extra : Nat) :=
  bindHash prior (contextHash (domainWord s (v 1)) target (installHash target fields w)
    (epochAt target w) (countAt target w)) auth extra

/-- The shared installation path increments the group write count, hashes
the updated group into the registration, and stores the stamped row. -/
theorem install (fork : CoveredFork s.benvStat.fork) (writable : s.isStatic=false)
    (room : Room M f (1504+managerSpace)) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 78000) (aligned : M.size%32=0) (af : (f+pad)%32=0) (small : pad<32)
    (ht : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (count : countAt target (words s b) < 2^64)
    (stampNZ : ∀ v, HeadUpdate target fields (words s b) v →
      stamp s target fields (words s b) v prior auth extra ≠ 0)
    (dateNZ : ∀ v, HeadUpdate target fields (words s b) v →
      dateHash oldRoot (stamp s target fields (words s b) v prior auth extra) s.benvStat.number ≠ 0)
    (stack : S.length ≤ 20) (gas : 500000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+500000 ∧ m.size=f+1696+pad ∧
      Room m (f+1504) managerSpace ∧ (∀ a, u.getCode a=b.getCode a) ∧
      (∃ c, HeadUpdate target fields (words s b) (words s c) ∧
        DatedFields s c u target fields
          (stamp s target fields (words s b) (words s c) prior auth extra)
          (epochAt target (words s b)) oldRoot) ∧
      SFunc.RunExact prog s (St b (Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
          Nat.toB256 ptr :: Nat.toB256 target :: tag :: j :: S) M G)
          t_202b_c101 (.returned (St u (j :: S) m g)) := by
  let P := fun o => ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+500000 ∧ m.size=f+1696+pad ∧
      Room m (f+1504) managerSpace ∧ (∀ a, u.getCode a=b.getCode a) ∧
      (∃ c, HeadUpdate target fields (words s b) (words s c) ∧
        DatedFields s c u target fields
          (stamp s target fields (words s b) (words s c) prior auth extra)
          (epochAt target (words s b)) oldRoot) ∧ o = Outcome.returned (St u (j :: S) m g)
  suffices Reaches prog s (St b (Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
          Nat.toB256 ptr :: Nat.toB256 target :: tag :: j :: S) M G) t_202b_c101 P by
    obtain ⟨_,⟨u,m,g,cost,sz,rm,code,written,rfl⟩,run⟩ := this
    exact ⟨u,m,g,cost,sz,rm,code,written,run⟩
  have push := fork.rules_push0
  have low := room.low
  obtain ⟨c,m,h,paid,sz,rm,kept,code,head,mem,run⟩ :=
    advance (G := G-23) (tag := Nat.toB256 8246) (n := 928+managerSpace)
      (S := Nat.toB256 0 :: Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 target :: tag :: j :: S)
      fork writable room lo hi high aligned af small ht lower outside key fits count (by wroom) (by omega)
  rw [show G = G-23+23 by omega]
  fwalk 6
  fby rx_callRet rfl run
  refine domain (n := 768+managerSpace) fork rm sz (by omega) small (by omega) (by wroom) (by omega) ?_
  intro m1 g1 sz1 r1 k1 cost
  have atHead : HeadAt m1 (f+480) (installHash target fields (words s b))
      (epochAt target (words s b)) (countAt target (words s b)) :=
    ⟨(k1 _ (by omega) (by omega)).trans mem.digestWord,
     (k1 _ (by omega) (by omega)).trans mem.epochWord,
     (k1 _ (by omega) (by omega)).trans mem.countWord⟩
  have epoch : epochAt target (words s b) < 2^64 := Nat.mod_lt _ (by decide)
  have nz := stampNZ _ head
  unfold stamp at nz
  refine register (n := 288+managerSpace) fork r1 sz1 (by omega) small (by omega)
    ht (by omega) atHead epoch count nz (by wroom) (by omega) ?_
  intro m2 g2 sz2 r2 k2 cost2
  have k := kept.thenKeep (k1.thenKeep k2 (by omega)) (by omega)
  let c' := afterSload s c (Nat.toB256 1)
  have same : words s c' = words s c := by
    funext a
    simp only [c',words,sto_afterSload]
  obtain ⟨u,N,g,cost3,last,final,codes,stored,finalRun⟩ :=
    write (b := c') (hp := f+480) (G := g2) (pad := pad) (tag := tag) (j := j) (y := Nat.toB256 0)
      (a := Nat.toB256 (contextHash (domainWord s (words s c 1)) target
        (installHash target fields (words s b)) (epochAt target (words s b)) (countAt target (words s b))))
      (stamp := stamp s target fields (words s b) (words s c) prior auth extra)
      (c := Nat.toB256 extra) (t := Nat.toB256 auth) (e := Nat.toB256 prior)
      fork writable r2 (by omega) (by omega) (by omega) (by omega) (by omega) small lower (by omega)
      ht (key.transport k lower outside) fits bounds (Hk_lt _) (by omega) (by omega)
      ((k2 _ (by omega) (by omega)).trans atHead.epochWord) epoch (dateNZ _ head) stack (by omega)
  rw [show f+576+160+480+128+160 = f+1504 by omega] at final
  refine ⟨_,⟨u,N,g,by omega,by omega,final,?_,⟨c',?_,?_⟩,rfl⟩,finalRun⟩
  · intro a
    rw [codes,code_load,code]
  · rw [same]
    exact head
  · rw [same]
    exact stored

end Blanc.Lift.FlatSafeOwner.Live.Update
