import FlatV.LiveRowWrite
import FlatV.BuildAdvanceErase
import FlatV.EditAdvance
import FlatV.LiveCommit

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {s : Sevm} {b : Devm} {M : Mem} {f n j pad t G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop} {entry : SFunc}

theorem headStore {i v : B256}
    (room : Room M f 0) (sz : M.size = n) (offset : i.toNat = j) (aligned : n % 32 = 0)
    (position : (j + pad) % 32 = 0) (small : pad < 32)
    (endWord : j+32 ≤ 81920) (near : j+32 ≤ n+672) (above : f ≤ j)
    (result : max n (j+32+pad) = t) (gas : 300 ≤ G)
    (k : ∀ (m : Mem) (g : Nat), G ≤ g+300 → m.size = t → Room m f 0 →
      Reaches prog s (St b S m g) entry P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) entry) P := by
  refine row_store sz offset aligned position small endWord near result gas fun g left size =>
    k _ _ left size ?_
  obtain ⟨wf,fp,lo,hi⟩ := room
  refine ⟨by mem_disch,?_,lo,hi⟩
  mem_simp
  exact fp

macro "headMove " prev:ident pre:ident " -> " next:ident post:ident " atIndex " i:term " withSize " n:term " padding " d:term : tactic =>
  `(tactic| refine headStore (pad := $d) (j := $i) (t := $n) $pre $prev
    (by onorm <;> omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) fun _ _ _ $next $post => ?_)

def Encoded (b : Devm) (start f pad : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (m : Mem) (g : Nat), start ≤ g+10000 ∧ m.size=f+384+pad ∧ Room m f 0 ∧
    o = .returned (St b (Nat.toB256 (f+384) :: S) m g)

def AdvancedTo (b : Devm) (start f pad : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (c : Devm) (m : Mem) (g : Nat), start ≤ g+120000 ∧ m.size=f+576+pad ∧
    (∀ a, c.getCode a=b.getCode a) ∧ o = .returned (St c (Nat.toB256 (f+480) :: S) m g)

end Blanc.Lift.FlatSafeOwner.Live.Update
