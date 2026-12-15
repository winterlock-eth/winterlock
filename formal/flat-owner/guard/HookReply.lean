import FlatV.HookRow
import FlatV.BundleRow

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G owner id : Nat}
    {tag : B256} {S : List B256} {live : Bundle.Live}

/-- Conditional semantics of a successful rowAt call at this exact
frame. The request, non-revert and ABI decoder are established here. -/
def Answer (s : Sevm) (b : Devm) (owner id : Nat) (live : Bundle.Live) :=
  ∀ out, StaticAnswered s b (Nat.toB256 owner).toAdr (Bundle.rowInput id) out →
    Bundle.RowOutput out live

private theorem read {out : Bytes} {a c e h : B256}
    (room : Room M f (608+n)) (ok : Bundle.RowOutput out live) (data : b.returnData = out)
    (p : SFunc.RunCut prog s [] (St b (a :: c :: e :: h :: S)
      (M.write f (out.take 288)) G) t_0bb5_c10 (.done (.returned d))) :
    ∃ m gas, Record m (f+288) n live.profile live.stamp ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (f+288) :: S) m gas)
        t_0bd9_c10 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have len := ok.size
  rw [List.take_of_length_le len.le] at p
  ow at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_write_disj,fp,data,len] at p
  onorm at p
  rw [show Nat.toB256 319 &&& ~~~Nat.toB256 31 = Nat.toB256 288 by decide] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := enter (k:=44) (by decide) rfl p
  obtain ⟨m,_,rfl,frame⟩ := decode (profile:=live.profile) (stamp:=live.stamp) (n:=n)
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ lo (by
      unfold mword
      mem_simp
      rw [Nat.sub_self]
      exact ok.profile) (by
      unfold mword
      mem_simp
      rw [Nat.add_sub_cancel_left]
      exact ok.stamp) a
  exact ⟨m,_,frame,p⟩

theorem call {len ptr lane nonce size base : B256} (fork : CoveredFork s.benvStat.fork)
    (addr : owner < 2^160) (small : id < 2^128)
    (answer : Answer s b owner id live) (room : Room M f (608+n))
    (p : SFunc.RunCut prog s [] (St b (len :: ptr :: lane :: Nat.toB256 id :: nonce :: size ::
      base :: Nat.toB256 owner :: S) M G) t_0b38_c10 (.done (.returned d))) :
    ∃ (u : Devm) (m : Mem) (gas : Nat), Bundle.StableFrame b u ∧
      Record m (f+288) n live.profile live.stamp ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 (f+288) :: Nat.toB256 0 :: len :: ptr :: lane ::
        Nat.toB256 id :: nonce :: size :: base :: Nat.toB256 owner :: S) m gas)
        t_0bd9_c10 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  have mask (k : Nat) : k &&& 340282366920938463463374607431768211455 = k % 2^128 :=
    and_low_mask k 128
  simp only [Nat.reducePow] at addr small
  simp only [fp,mask,Nat.reducePow,Nat.mod_eq_of_lt small] at p
  onorm at p
  ocall p with u success out post bound answered code
  ow at p
  obr p with good
  have yes := answered (post.flag.resolve_left (eqCheck_eq_zero (eqCheck_ne_zero good)))
  have st : Bundle.StableFrame b u := ⟨funext post.stor,code⟩
  onorm at yes
  have length : (2^256+(36+f)-f)%2^256 = 36 := by omega
  simp only [Nat.reducePow] at length
  rw [length] at yes
  mem_simp at yes
  simp only [Nat.sub_self] at yes
  have ok := answer out yes
  onorm at p
  obtain ⟨m,_,frame,p⟩ := read (n:=n) ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
    ok post.returnData p
  exact ⟨u,m,_,st,frame,p⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Row
