import FlatV.BuildWalk
import FlatV.RecoverEntry
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem differentKey {flag : B256}
    (size : 768 ≤ M.size) (al : M.size%32=0)
    (ptr : mword M 448 = Nat.toB256 576)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (material : mword M 608 = Nat.toB256 (stored s b (cdw s 4)).material)
    (different : (stored s b (cdw s 4)).id ≠ cdw s 100 ∨
      (stored s b (cdw s 4)).material ≠ cdw s 132)
    (stack : S.length ≤ 2) (gas : 500 ≤ G)
    (tail : ∀ g, G ≤ g+500 →
      Reaches prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M g) t_0be0_c12 P) :
    Reaches prog s (St b (flag :: Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0b8c_c11 P := by
  have key : (stored s b (cdw s 4)).id < 2^256 := sto_lt b s.currentTarget (mapSlot (cdw s 4) 3)
  have mat : (stored s b (cdw s 4)).material < 2^256 := sto_lt b s.currentTarget (mapSlot (cdw s 4) 3+1)
  have c := cdw_lt s 100
  have d := cdw_lt s 132
  simp only [Reset.args,List.cons_append,List.nil_append]
  fpay 300
  fwalk 2
  fby rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl rfl al (by omega) ptr (by wroom)
  fby rx_mloadN (i':=576) (v:=Nat.toB256 (stored s b (cdw s 4)).id) rfl rfl al (by omega) id (by wroom)
  fwalk 8
  by_cases same : (stored s b (cdw s 4)).id = cdw s 100
  · fby rx_btz (by onorm; omega)
    fwalk 2
    fby rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl rfl al (by omega) ptr (by wroom)
    fwalk 2
    fby rx_mloadN (i':=608) (v:=Nat.toB256 (stored s b (cdw s 4)).material) rfl rfl al (by omega) material (by wroom)
    fwalk 8
    fby rx_bs (by onorm; omega)
    exact tail _ (by omega)
  fby rx_branchTo_succ (j:=12) (g:=t_0ba9_c12) (by onorm; omega) rfl
  fwalk 3
  fby rx_bs (by onorm; omega)
  exact tail _ (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Recover
