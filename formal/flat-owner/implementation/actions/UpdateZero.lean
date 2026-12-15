import FlatV.LiveRowWrite
import FlatV.EditDeleteGuard

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f n G pad : Nat} {S : List B256}
    {F : SFunc} {P : Outcome → Prop}

/-- Reuse the compiler's zero initialization of a six-word key for deletion
and construction of a replacement root. Each call checks its actual suffix. -/
def prefixSteps : Nat → SFunc → SFunc → SFunc
  | k+1, .next op rest, tail => .next op (prefixSteps k rest tail)
  | _, _, tail => tail

theorem zeroKey (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (near : f ≤ M.size) (upper : M.size ≤ f+63) (al : M.size%32=0)
    (hi : f+192 ≤ 81920) (af : (f+pad)%32=0) (small : pad<32)
    (stack : S.length ≤ 30) (gas : 2500 ≤ G)
    (tail : ∀ (m : Mem) g, G ≤ g+2500 → m.size=f+192+pad → Room m (f+192) n →
      Keeps M m f → Edit.Blank m f → Reaches prog s (St b (Nat.toB256 f :: S) m g) F P) :
    Reaches prog s (St b S M G) (prefixSteps 43 t_0d38_c61 F) P := by
  obtain ⟨wf,fp,low,limit⟩ := room
  have push := fork.rules_push0
  fpay 80
  fwalk 2
  fby rx_mloadN (i':=64) rfl rfl al (by omega) fp (by wroom)
  fwalk 4
  fby rx_mstoreN (i':=64) (c:=3) rfl rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 3
  have sz : (M.write 64 (Nat.toB256 (f+192)).toBytes).size = M.size :=
    Mem.size_write_word_of_le rfl (by omega)
  rw [show Nat.toB256 f + Bytes.toB256 [192] = Nat.toB256 (f+192) from add_eq f 192]
  rowMove sz -> a atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 30
  fwalk 5
  rowMove a -> c atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 30
  fwalk 5
  rowMove c -> d atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 30
  fwalk 5
  rowMove d -> e atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 30
  fwalk 5
  rowMove e -> h atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 30
  fwalk 6
  rowMove h -> last atIndex (f+160) withSize (f+192+pad) padding pad
  refine tail _ _ (by omega) last ⟨by mem_disch,?_,by omega,by omega⟩ ?_ ?_
  · mem_simp
  · intro j l u
    unfold mword
    mem_simp
  · unfold Edit.Blank mword
    mem_simp
    simp
    decide

end Blanc.Lift.FlatSafeOwner.Live.Update
