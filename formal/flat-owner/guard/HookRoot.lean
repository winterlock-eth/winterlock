import FlatV.HookReply
import FlatV.PreviewGate

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 460000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G owner id : Nat}
    {tag : B256} {S : List B256} {live : Bundle.Live}

/-- Only the historical image needs the extra row getter. -/
def RootAnswer (s : Sevm) (b : Devm) (owner id : Nat) (live : Bundle.Live) :=
  ∀ out, StaticAnswered s b (Nat.toB256 owner).toAdr (Bundle.historyInput id) out →
    out = toU8 (be 32 live.root.val)

private theorem load {v : B256} (hi : f < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: v :: tag :: S) M G) t_12ab_c45 (.returned d)) :
    ∃ gas, d = St b (mword M f :: S) (M.read f 32).2 gas := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

private theorem readRoot {out : Bytes} {a c e h : B256} {root : Guard.Word}
    (room : Room M f (32+n)) (ok : out = toU8 (be 32 root.val)) (data : b.returnData = out)
    (p : SFunc.RunCut prog s [] (St b (a :: c :: e :: h :: S)
      (M.write f (out.take 32)) G) t_0cba_c10 (.done (.returned d))) :
    ∃ m gas, Room m (f+32) n ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 root.val :: S) m gas)
        t_0ce5_c11 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have len : out.length = 32 := by rw [ok,← toBytes_toB256,B256.length_toBytes]
  rw [List.take_of_length_le len.le] at p
  ow at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_write_disj,fp,data,len] at p
  onorm at p
  rw [show Nat.toB256 63 &&& ~~~Nat.toB256 31 = Nat.toB256 32 by decide] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := enter (k:=45) (by decide) rfl p
  obtain ⟨_,rfl⟩ := load (f:=f) (by omega) a
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  unfold mword at p
  rw [ok,← toBytes_toB256] at p
  mem_simp at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  · intro j low high
    unfold mword
    mem_simp

theorem callRoot {len ptr lane nonce size base : B256} (fork : CoveredFork s.benvStat.fork)
    (addr : owner < 2^160) (small : id < 2^128)
    (slack : 4 ≤ n) (answer : RootAnswer s b owner id live) (room : Room M f (32+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 0 :: tag :: len :: ptr :: lane :: Nat.toB256 id ::
      nonce :: size :: base :: Nat.toB256 owner :: S) M G) t_0c41_c10 (.done (.returned d))) :
    ∃ (u : Devm) (m : Mem) (gas : Nat), Bundle.StableFrame b u ∧
      Room m (f+32) n ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 live.root.val :: Nat.toB256 0 :: tag :: len :: ptr :: lane ::
        Nat.toB256 id :: nonce :: size :: base :: Nat.toB256 owner :: S) m gas)
        t_0ce5_c11 (.done (.returned d)) := by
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
  obtain ⟨m,_,left,kept,p⟩ := readRoot (n:=n) (root:=live.root) ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
    ok post.returnData p
  refine ⟨u,m,_,st,left,?_,p⟩
  intro j low high
  rw [kept j low high]
  unfold mword
  mem_simp

end Blanc.Lift.FlatTransactionGuard.Hook.Row
