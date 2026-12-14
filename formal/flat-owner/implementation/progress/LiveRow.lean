import FlatV.LiveRowPrefix
import FlatV.LiveRowLoad

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {M : Mem} {G pad n f z : Nat} {tag : B256} {S : List B256}

/-- A fresh row returns the second allocation. The initial blank allocation
and the two freshness comparisons preserve the pre-existing memory and state. -/
theorem row_lookup (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+(320+(320+n)))) (hz : z < 2^128)
    (era : sto b s.currentTarget 0 % 2^64 = (rowData (sto b s.currentTarget) (mapSlot z 3)).era)
    (epoch : rowHead (sto b s.currentTarget) z = (rowData (sto b s.currentTarget) (mapSlot z 3)).epoch)
    (lo : 96 ≤ M.size) (near : f ≤ M.size+32) (high : f+640 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+pad)%32=0) (small : pad < 32) (len : S.length ≤ 40) (gas : 30000 ≤ G) :
    ∃ c m g, G ≤ g+30000 ∧ c.state = b.state ∧ m.size = max M.size (f+640+pad) ∧
      RowFrame m (f+320) n (rowData (sto b s.currentTarget) (mapSlot z 3)) ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74
        (.returned (St c (Nat.toB256 (f+320) :: S) m g)) := by
  have reached : Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74
      (RowOut b G (max M.size (f+640+pad)) (f+320) S) := by
    refine row_prefix fork room hz lo near high aligned align small len (by omega) ?_
    intro m g paid size free
    rw [show max M.size (f+640+pad) = max m.size (f+320+320+pad) by omega]
    exact row_load (pad := pad) fork free hz era epoch (by omega) (by omega) (by omega) (by omega)
      small len (by omega) paid
  obtain ⟨_,⟨c,m,g,left,same,size,rfl⟩,run⟩ := reached
  have result := rowLookup fork room hz (_root_.Blanc.Lift.Init.Member.erase_exact run)
  simp only [lookupData,era,epoch,↓reduceIte] at result
  obtain ⟨_,i,stack,frame,_,keeps⟩ := result
  have wide := frame.room.high
  have ptr : i = f+320 :=
    toB256_eq_of_lt (by omega) (by omega) (List.cons.inj stack).1.symm
  subst i
  exact ⟨c,m,g,left,same,size,frame,keeps,run⟩

end Blanc.Lift.FlatSafeOwner.Live
