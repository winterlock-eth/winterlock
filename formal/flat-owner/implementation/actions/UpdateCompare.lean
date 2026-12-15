import FlatV.UpdateEncoding
import FlatV.UpdateWriteKey
import FlatV.LiveDigestSeal
import FlatV.UpdateEntry
import FlatV.EditDeleteGuard

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n j G : Nat} {tag blank issuer : B256}
    {S : List B256} {P : Outcome → Prop}

theorem compareCandidate (room : Room M f (224+n)) (size : M.size=f+28)
    (hi : f ≤ 42000) (af : (f+28)%32=0)
    (fields : Edit.Fits s 68) (zero : Edit.editKeyBytes s = List.replicate 192 0)
    (none : Edit.sliceLen s 292 = 0) (stack : S.length ≤ 2) (gas : 6000 ≤ G)
    (tail : ∀ (m : Mem) g, G ≤ g+6000 → m.size=f+224+28 → Room m (f+224) n →
      Reaches prog s (St b (blank :: 0 :: issuer :: (args s ++ tag :: S)) m g) t_0eb1_c15 P) :
    Reaches prog s (St b (Nat.toB256 (Hk (List.replicate 192 0)) :: blank :: 0 :: issuer ::
      (args s ++ tag :: S)) M G) (tailAt 19 t_0e30_c65) P := by
  let st := Nat.toB256 (Hk (List.replicate 192 0)) :: blank :: 0 :: issuer :: (args s ++ tag :: S)
  have short : st.length ≤ 16 := by
    simp only [st,args,List.length_cons,List.length_append,List.length_nil]; omega
  have low := room.low
  have high := room.high
  obtain ⟨m,g,cost,sz,rm,eq,call⟩ :=
    encodeCandidate (G:=G-35) (b:=b) (tag:=Nat.toB256 3671) (S:=st) (j:=32) (n:=n)
      room (by omega) (by omega) (by omega) (by omega) (by omega : (f+32+28)%32=0)
      (by decide) fields (by omega) (by omega)
  simp only [st,args,List.cons_append,List.nil_append] at call ⊢
  rw [show G = G-35+35 by omega]
  fwalk 2
  fby rx_mloadN (i':=64) rfl size af (by omega) room.free (by wroom)
  fwalk 6
  rw [show Bytes.toB256 [32] + Nat.toB256 f = Nat.toB256 (f+32) by
    change Nat.toB256 32 + _ = _
    rw [add_eq,Nat.add_comm]]
  fby rx_callRet rfl call
  fpay 1
  fwalk 1
  refine hash_value (F:=tailAt 19 t_0e57_c65) (n:=192) (δ:=28) (f:=f)
    sz rm.wf low (by omega) (by omega) rm.free (by wroom) (by change 117 ≤ _; omega) ?_
  intro t word h ts wf fp paid hw _
  change _ ≤ h+117 at paid
  rw [hw,eq,zero]
  fpay 80
  fwalk 5
  fby rx_btz (by simp [B256.eqCheck])
  fwalk 7
  fby rx_bs (by rw [none]; decide)
  exact tail _ _ (by omega) (by omega) ⟨wf,fp,by omega,by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
