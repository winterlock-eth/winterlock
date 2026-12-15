import FlatV.RecoverEntryApproval
import FlatV.RecoverCopy
import FlatV.CatalogBeginArg

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

/-- The successor accepts the same plan under role one. Both approval
checks leave the issuer pointer, stamp and profile below the allocator. -/
theorem accept {u : Devm} (fork : CoveredFork s.benvStat.fork) (pr : Preserves b u)
    (room : Room M f 100000) (near : f ≤ M.size) (upper : M.size ≤ f+63)
    (aligned : M.size%32=0) (lo : 768 ≤ f) (hi : f ≤ 40000) (al : (f+28)%32=0)
    (ptr : mword M 448 = Nat.toB256 576)
    (stamp : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (fresh : FreshRow s b (cdw s 4)) (enabled : Enabled s b (cdw s 100))
    (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (cap : (Edit.sliceLen s 196).toNat ≤ 32768)
    (ok : Approval s b (cdw s 100) (cdw s 132) 0 0
      (Nat.toB256 (Reset.resetHash s (words s b) 1)) (Edit.slicePtr s 196) (Edit.sliceLen s 196))
    (lower : 164 ≤ s.data.length) (limit : s.data.length < 2^64)
    (stack : S.length ≤ 2) (gas : 3300000 ≤ G)
    (tail : ∀ c m g j, Preserves b c → G ≤ g+3200000 → Room m j 100000 →
      j ≤ m.size → m.size ≤ j+63 → m.size%32=0 → 768 ≤ j → j ≤ 76000 → (j+24)%32=0 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      Reaches prog s (St c (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0c8b_c94 P) :
    Reaches prog s (St u (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0bf9_c12 P := by
  let input := Nat.toB256 448 :: (Reset.args s ++ tag :: S)
  have short : input.length ≤ 12 := by
    simp only [input,Reset.args,List.length_cons,List.length_append,List.length_nil]
    omega
  have space : Room M f (128+(384+2048)) := ⟨room.wf,room.free,room.low,by omega⟩
  obtain ⟨N,h,cost,sz,r,first,plan,read⟩ := copy (G:=G-41) (tag:=Nat.toB256 3086) (b:=u)
    (S:=Nat.toB256 3191 :: Nat.toB256 3211 :: input)
    fork space (by omega) upper aligned (by omega) al (by decide)
    lower limit era heir (by wroom) (by omega)
  simp only [input,Reset.args,List.cons_append,List.nil_append] at read ⊢
  rw [show G = G-41+41 by omega]
  fwalk 4
  fby rx_calldatasize (by wroom)
  fwalk 7
  rw [Catalog.endArg limit]
  fby rx_callRet rfl read
  refine root (S:=Nat.toB256 3211 :: input) fork r sz (by omega) (by decide) (by omega)
    le_rfl plan (by wroom) (by omega) ?_
  intro m g paid size space' second key
  have keep := first.thenKeep second (by omega)
  refine approval (tag:=tag) (S:=S) (f:=f) fork pr space' size al lo hi key
    ((keep 448 (by decide) (by omega)).trans ptr)
    ((keep 480 (by decide) (by omega)).trans stamp)
    ((keep 576 (by decide) (by omega)).trans id)
    fresh enabled era heir cap ok stack (by omega) ?_
  intro c t j k pv spent
  exact tail c t j k pv (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Recover
