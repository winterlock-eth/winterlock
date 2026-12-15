import FlatV.BundleRow
import FlatV.HookEntry

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G nonce threshold : Nat} {tag : B256} {S : List B256}

/-- External Safe semantics. Only answers on this guard's storage snapshot
are constrained. The getter calls and their success are proved below. -/
structure Replies (s : Sevm) (b : Devm) (nonce threshold : Nat) : Prop where
  nonceReply : ∀ (u : Devm) out, u.getStor = b.getStor →
    StaticAnswered s u (Nat.toB256 account).toAdr [0xaf,0xfe,0xd0,0xe0] out →
    out = (Nat.toB256 (nonce+1)).toBytes
  thresholdReply : ∀ (u : Devm) out, u.getStor = b.getStor →
    StaticAnswered s u (Nat.toB256 account).toAdr [0xe7,0x52,0x35,0xb8] out →
    out = (Nat.toB256 threshold).toBytes
  nonceBound : nonce + 1 < 2^256

private theorem read {x : B256} (small : f < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: x :: tag :: S) M G) t_12ab_c45 (.returned d)) :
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

/-- The compiler emits the same two ABI getter sequences with distinct
selectors and continuations. Reuse the call and allocator proof. -/
local macro "queryGetter " p:ident f:ident fp:ident small:ident sel:ident reply:term:max val:term:max
    " with " u:ident st:ident : tactic => `(tactic| (
  ow at $p:ident
  onorm at $p:ident
  rw [($fp)] at $p:ident
  onorm at $p:ident
  mem_simp at $p:ident
  simp only [($fp)] at $p:ident
  onorm at $p:ident
  ocall $p:ident with $u:ident success out post bound answered code
  ow at $p:ident
  obr $p:ident with good
  have yes := answered (post.flag.resolve_left (eqCheck_eq_zero (eqCheck_ne_zero good)))
  have $st:ident := Bundle.StableFrame.mk (after:=$u) (funext post.stor) code
  onorm at yes
  mem_simp at yes
  simp only [Nat.sub_self] at yes
  have size : (2^256+(4+$f)-$f)%2^256 = 4 := by omega
  have selector := $sel
  simp only [Nat.reducePow,Nat.reduceMul] at size selector
  rw [size,selector] at yes
  have result := ($reply) out yes
  subst out
  onorm at $p:ident
  ow at $p:ident
  onorm at $p:ident
  simp (disch := mem_disch) only [read_snd,read_write_disj,post.returnData,B256.length_toBytes,
    List.take_of_length_le (show (Nat.toB256 ($val)).toBytes.length ≤ 32 by rw [B256.length_toBytes])] at $p:ident
  onorm at $p:ident
  mem_simp at $p:ident
  simp only [($fp),show Nat.toB256 63 &&& ~~~Nat.toB256 31 = Nat.toB256 32 by decide] at $p:ident
  onorm at $p:ident
  obtain ⟨_,_,a,$p:ident⟩ := enter (k:=45) (by decide) rfl $p:ident
  obtain ⟨_,eq⟩ := read $small a
  cases eq
  unfold mword at $p:ident
  mem_simp at $p:ident
  ))

theorem getNonce (fork : CoveredFork s.benvStat.fork) (replies : Replies s b nonce threshold) (room : Room M f (n+32))
    (run : SFunc.Run prog s (St b S M G) t_05fc_c53 (.returned d)) :
    ∃ (u : Devm) (m : Mem) (gas : Nat), Bundle.StableFrame b u ∧ Room m (f+32) n ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 nonce :: Nat.toB256 0 :: S) m gas)
        t_0696_c53 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have small : f < 2^256 := by omega
  have p := run.cut
  have sel : (Nat.toB256 (0xaffed0e0*2^224)).toBytes.sliceD 0 4 0 =
    [0xaf,0xfe,0xd0,0xe0] := by decide +kernel
  queryGetter p f fp small sel (fun out => replies.nonceReply b out rfl) (nonce+1) with u st
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=46) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := subWord a
  rw [Nat.toB256_sub_toB256 (by omega : 1 ≤ nonce+1) replies.nonceBound,
    Nat.add_sub_cancel] at p
  refine ⟨u,_,_,st,⟨by mem_disch,?_,by omega,by omega⟩,p⟩
  mem_simp

theorem getThreshold {v : Devm} (fork : CoveredFork s.benvStat.fork)
    (replies : Replies s b nonce threshold) (same : Bundle.StableFrame b v) (room : Room M f (n+32))
    (p : SFunc.RunCut prog s [] (St v (Nat.toB256 nonce :: Nat.toB256 0 :: S) M G)
      t_0696_c53 (.done (.returned d))) :
    ∃ (u : Devm) (m : Mem) (gas : Nat), Bundle.StableFrame b u ∧ Room m (f+32) n ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 threshold :: Nat.toB256 0 :: Nat.toB256 nonce :: S)
        m gas) t_0726_c53 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have small : f < 2^256 := by omega
  have sel : (Nat.toB256 (0xe75235b8*2^224)).toBytes.sliceD 0 4 0 =
    [0xe7,0x52,0x35,0xb8] := by decide +kernel
  queryGetter p f fp small sel (fun out => replies.thresholdReply v out same.stor) threshold with u st
  refine ⟨u,_,_,same.trans st,⟨by mem_disch,?_,by omega,by omega⟩,p⟩
  mem_simp

end Blanc.Lift.FlatTransactionGuard.Hook
