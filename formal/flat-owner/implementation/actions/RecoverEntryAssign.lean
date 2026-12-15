import FlatV.RecoverCopyMemory
import FlatV.UpdateZero
import FlatV.ResetRoot

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

def goTo (k : Nat) : SFunc → SFunc
  | .next op rest => .next op (goTo k rest)
  | .jump _ => .jump k
  | other => other

theorem assign {k : Nat} {dest : SFunc} (next : prog[k]? = some dest)
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (size : M.size = f+pad) (al : M.size%32=0) (small : pad<32) (high : f ≤ 79000)
    (before : p+128 ≤ f) (lo : 128 ≤ p)
    (profile : mword M (p+64) = Nat.toB256 (cdw s 100))
    (material : mword M (p+96) = Nat.toB256 (cdw s 132))
    (stack : S.length ≤ 17) (gas : 6000 ≤ G)
    (tail : ∀ m g, G ≤ g+6000 → m.size=f+192+pad → Room m (f+192) n → Keeps M m f →
      Reset.RootAt s m f → Reaches prog s (St b (Nat.toB256 f :: S) m g) dest P) :
    Reaches prog s (St b (Nat.toB256 p :: tag :: S) M G) (goTo k (tailAt 45 t_0c0e_c12)) P := by
  obtain ⟨wf,fp,low,hi⟩ := room
  have push := fork.rules_push0
  fpay 60
  fwalk 2
  fby rx_mloadN (i':=64) rfl rfl al (by omega) fp (by wroom)
  fwalk 4
  rw [show Nat.toB256 f + Bytes.toB256 [192] = Nat.toB256 (f+192) from add_eq f 192]
  fby rx_mstoreN (i':=64) (n:=M.size) (c:=3) rfl rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 3
  have a : (M.write 64 (Nat.toB256 (f+192)).toBytes).size = M.size :=
    Mem.size_write_word_of_le rfl (by omega)
  fby rx_mloadN (i':=p+64) (v:=Nat.toB256 (cdw s 100)) (by onorm; omega)
    a al (by omega) (by unfold mword at *; mem_simp; exact profile) (by wroom)
  fwalk 1
  rowMove a -> a1 atIndex f withSize (f+32+pad) padding pad
  fpay 40
  fwalk 4
  fby rx_mloadN (i':=p+96) (v:=Nat.toB256 (cdw s 132)) (by onorm; omega)
    a1 (by omega) (by omega) (by unfold mword at *; mem_simp; exact material) (by wroom)
  fwalk 3
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 30
  fwalk 6
  rowMove a2 -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 30
  fwalk 5
  rowMove a3 -> a4 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 30
  fwalk 3
  rowMove a4 -> a5 atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 30
  fwalk 4
  rowMove a5 -> a6 atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 11
  fwalk 1
  fby rx_jump (fs:=prog) (j:=k) (g:=dest) next
  refine tail _ _ (by omega) a6 ⟨by mem_disch,?_,by omega,by omega⟩ ?_ ?_
  · mem_simp
  · intro j l u
    unfold mword
    mem_simp
  refine ⟨⟨low,by omega,cdw_lt ..,(by decide : 0 < 256),?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [mword,Reset.rootKey]; mem_simp
  all_goals rw [Nat.sub_self]; rfl

end Blanc.Lift.FlatSafeOwner.Live.Recover
