import FlatV.LiveActiveFetch
import FlatV.LiveActiveInit

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {s : Sevm} {b : Devm} {M : Mem} {f n id G : Nat} {tag : B256}
    {S : List B256}

/-- An admitted profile without a tombstone passes the compiled activity
check if both code checks match. The cost includes cold storage reads,
account accesses and expansion through the six-word profile. -/
theorem active {δ : Nat} (fork : CoveredFork s.benvStat.fork) (space : Room M f (192+n))
    (lo : 96 ≤ M.size) (near : f ≤ M.size+32) (high : f+192 ≤ 81920)
    (aligned : M.size % 32 = 0) (fits : M.size < 2^256) (fa : (f+δ)%32=0) (small : δ<32)
    (gate : Gate s b id) (matchCode : ProfileMatches b (evmProfile s b id))
    (adapter : (b.getCode (Nat.toB256 (evmProfile s b id).adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 (evmProfile s b id).dependency ≠ 0 → (b.getCode (Nat.toB256 (evmProfile s b id).dependency).toAdr).size < 2^256)
    (room : S.length ≤ 40) (gas : 40000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g : Nat), G ≤ g+40000 ∧ c.state = b.state ∧
      m.size = max M.size (f+192+δ) ∧ Room m (f+192) n ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 id :: tag :: S) M G) t_0fde_c54
        (.returned (St c (Nat.toB256 1 :: S) m g)) := by
  let P : Outcome → Prop := fun o => ∃ (c : Devm) (m : Mem) (g : Nat), G ≤ g+40000 ∧
    c.state = b.state ∧ m.size = max M.size (f+192+δ) ∧ Room m (f+192) n ∧ Keeps M m f ∧
    o = .returned (St c (Nat.toB256 1 :: S) m g)
  suffices Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_0fde_c54 P by
    obtain ⟨_,⟨c,m,g,cost,st,size,sp,k,rfl⟩,done⟩ := this
    exact ⟨c,m,g,cost,st,size,sp,k,done⟩
  refine activeGate fork space lo aligned gate room (by omega) ?_
  intro u m0 g0 x y us sz0 sp0 k0 fee0
  refine activeInit fork sp0 (by omega) (by omega) room (by omega) ?_
  intro m g1 sz sp k fee1
  refine activeFetch (M := m) (id := id) (f := f) fork (by omega) high (by omega) room (by omega) ?_
  intro v g vs fee
  have state := vs.trans us
  let out := profileBuffer s u m f id
  have size : out.size = max M.size (f+192+δ) :=
    (profileSize s u id fa small (by omega) (by omega : 96 ≤ m.size)).trans (by rw [sz,sz0])
  have align : out.size % 32 = 0 := by
    rw [size,Nat.max_def]
    split <;> omega
  obtain ⟨post,keeps,fields⟩ := profileFrame s u id sp
  have wordsEq : words s u = words s b :=
    funext (sto_of_stor (congrFun (fromState us)) s.currentTarget)
  have prof : evmProfile s u id = evmProfile s b id := by
    unfold evmProfile; rw [wordsEq]
  rw [prof] at fields
  have code (a : Adr) : v.getCode a = b.getCode a := by
    unfold Devm.getCode Devm.getAcct; rw [state]
  obtain ⟨c,r,h,sc,done⟩ := activeFinish (G := g) (y := y) (id := id) (tag := tag)
    fork align (by omega) (by omega) fields (matchCode.transport state.symm)
    (by rw [code]; exact adapter) (by rw [code]; exact dep) room (by omega)
  exact ⟨_,⟨c,out,r,by omega,sc.trans state,size,post,
    k0.thenKeep (k.thenKeep keeps (le_refl f)) (le_refl f),rfl⟩,done⟩

end Blanc.Lift.FlatSafeOwner.Live
