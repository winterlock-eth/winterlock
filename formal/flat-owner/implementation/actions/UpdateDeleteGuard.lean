import FlatV.UpdateCompare
import FlatV.UpdateZero
import FlatV.EditDeleteGuard

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n j G : Nat} {tag blank issuer : B256}
    {S : List B256} {P : Outcome → Prop}

theorem deleteGuard (fork : CoveredFork s.benvStat.fork) (room : Room M f (640+n))
    (near : f ≤ M.size) (upper : M.size ≤ f+63) (al : M.size%32=0)
    (hi : f ≤ 40000) (af : (f+28)%32=0)
    (fields : Edit.Fits s 68) (zero : Edit.editKeyBytes s = List.replicate 192 0)
    (none : Edit.sliceLen s 292 = 0) (stack : S.length ≤ 2) (gas : 15000 ≤ G)
    (tail : ∀ (m : Mem) g, G ≤ g+15000 → m.size=f+640+28 → Room m (f+640) n →
      Reaches prog s (St b (Nat.toB256 f :: 0 :: issuer :: (args s ++ tag :: S)) m g) t_0eb1_c15 P) :
    Reaches prog s (St b (0 :: issuer :: (args s ++ tag :: S)) M G) t_0de8_c65 P := by
  let st := Nat.toB256 f :: 0 :: issuer :: (args s ++ tag :: S)
  have short : st.length ≤ 15 := by
    simp only [st,args,List.length_cons,List.length_append,List.length_nil]; omega
  have low := room.low
  have high := room.high
  refine zeroKey (F:=tailAt 43 t_0de8_c65) (n:=224+(224+n)) fork ⟨room.wf,room.free,low,by omega⟩ near upper al (by omega)
    af (by decide) (by simp only [st,List.length_cons] at short ⊢; omega) (by omega) ?_
  intro m g paid sz rm _ blank
  obtain ⟨t,h,cost,ts,rt,call⟩ :=
    packKey (b:=b) (G:=g-56) (s:=s) (S:=st) (tag:=Nat.toB256 3632) (ptr:=f) (f:=f+192+32)
      (pad:=28) rm (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,k,eq,_,hash⟩ := Edit.blankEncoding (n:=224+n) (S:=st) (tag:=Nat.toB256 3632)
    (s:=s) (b:=b) (G:=g-56) (d:=St b (Nat.toB256 (f+192+32+192) :: st) t h) rm le_rfl blank
    (by rw [Nat.add_comm 32]; exact _root_.Blanc.Lift.Init.Member.erase_exact call)
  have tv := congrArg Devm.memory eq
  simp only [St.memory] at tv
  subst v
  simp only [st,args,List.cons_append,List.nil_append] at call ⊢
  rw [show g = g-56+56 by omega]
  fwalk 3
  fby rx_btz rfl
  fwalk 3
  fby rx_mloadN (i':=64) rfl sz (by omega) (by omega) rm.free (by wroom)
  fwalk 6
  rw [show Bytes.toB256 [32] + Nat.toB256 (f+192) = Nat.toB256 (f+192+32) by
    change Nat.toB256 32 + _ = _
    rw [add_eq,Nat.add_comm]]
  fby rx_callRet rfl call
  fpay 1
  fwalk 1
  refine hash_value (F:=tailAt 19 t_0e30_c65) (n:=192) (δ:=28) (f:=f+192)
    ts rt.wf (by omega) (by omega) (by omega) rt.free (by wroom) (by change 117 ≤ _; omega) ?_
  intro u word j us wf fp spent hw _
  change _ ≤ j+117 at spent
  rw [hw,hash]
  refine compareCandidate (n:=n) (f:=f+192+224) (tag:=tag) (S:=S) (issuer:=issuer)
    (blank:=Nat.toB256 f) ⟨wf,fp,by omega,by omega⟩ (by omega) (by omega) (by omega)
    fields zero none stack (by omega) ?_
  intro v k price vs sp
  exact tail v k (by omega) vs sp

end Blanc.Lift.FlatSafeOwner.Live.Update
