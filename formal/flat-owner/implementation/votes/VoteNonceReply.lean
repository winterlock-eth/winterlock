import FlatV.VoteNonceRuns
import FlatV.VoteSplitWords
import FlatV.LiveAnswer

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
  {P : Outcome → Prop}

/-- Only transaction signatures ask the caller for its incremented nonce. -/
structure NonceAnswer (s : Sevm) (b : Devm) : Prop where
  depth : s.depth ≠ 0
  plain : getDelegatedCodeAddress (b.state.getCode s.caller) = none
  regular : s.benvStat.rules.isPrecomp s.caller = false
  answer : ∃ V, V ≤ 500000 ∧ RunsAt s b.state s.caller [0xaf,0xfe,0xd0,0xe0]
    (toU8 (be 32 (Sign.nonce s+1))) V

theorem rxCaller {fs : List SFunc} {f : SFunc} {o : Outcome} (hroom : S.length < 1024)
    (k : SFunc.RunExact fs s (St b (s.caller.toB256 :: S) M G) f o) :
    SFunc.RunExact fs s (St b S M (G + 2)) (.next (.reg .caller) f) o :=
  .next (Ninst.runCompiled_pushItem (devm := St b S M (G + 2)) (G := G) (cost := gBase)
    (by rintro ⟨⟩) rfl rfl hroom) k

private theorem nonceDecode (fork : CoveredFork s.benvStat.fork) (size : M.size = 800) (stack : S.length ≤ 30) :
    SFunc.RunExact prog s (St b (Nat.toB256 738 :: Nat.toB256 770 :: tag :: S) M (G+56))
      t_3551_c147 (.returned (St b (mword M 738 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt rfl (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 2
  refine rx_mloadN (i' := 738) rfl size (by decide) (by decide) rfl (by wroom) ?_
  owalk 3
  exact rx_ret

theorem nonceReply {a b₁ c : B256} (fork : CoveredFork s.benvStat.fork)
    (data : b.returnData = toU8 (be 32 (Sign.nonce s + 1)))
    (room : Room M 738 100000) (size : M.size = 800)
    (word : mword M 738 = Nat.toB256 (Sign.nonce s + 1))
    (stack : S.length ≤ 24) (gas : 176 ≤ G)
    (tail : ∀ m g, Room m 770 100000 → m.size = 800 → G ≤ g+176 →
      Reaches prog s (St b (Nat.toB256 (Sign.nonce s) :: S) m g) t_16b3_c24 P) :
    Reaches prog s (St b (1 :: a :: b₁ :: c :: Nat.toB256 (Sign.nonce s+1) ::
      Nat.toB256 (Sign.nonce s) :: S) M G) (tailAt 26 t_160f_c129) P := by
  let m := M.write 64 (Nat.toB256 770).toBytes
  have wf := room.wf
  have size' : m.size = 800 := by unfold m; rw [Mem.size_write_word_at,size]; decide
  have room' : Room m 770 100000 :=
    ⟨by unfold m; mem_disch,by unfold m; mem_simp,by decide,by decide⟩
  have value : mword m 738 = Nat.toB256 (Sign.nonce s+1) := by
    unfold m mword
    mem_simp
    exact word
  have push := fork.rules_push0
  obtain ⟨o,h,r⟩ := tail m (G-176) room' size' (by omega)
  refine ⟨o,h,?_⟩
  rw [show G = G-176+176 by omega]
  owalk 4
  refine rx_bs (by decide) ?_
  owalk 6
  refine rx_mloadN (i' := 64) rfl size (by decide) (by decide) room.free (by wroom) ?_
  owalk 2
  rw [data,toU8_length,be_length]
  refine rx_not rfl (by wroom) ?_
  owalk 8
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m) rfl size rfl rfl ?_
  owalk 8
  refine rx_callRet rfl (nonceDecode fork size' (by wroom)) ?_
  rw [value]
  owalk 3
  refine rx_branchTo_succ (g := t_16b3_c24) ?_ rfl r
  simp only [B256.eqCheck,ite_true]
  decide

end Blanc.Lift.FlatSafeOwner.Live.Vote
