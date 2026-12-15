import FlatV.CatalogBeginRest

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad u G : Nat} {tag : B256}
    {S : List B256}

/-- Both the initial hash and the later presence check decode this same profile.
    The padding parameter allows a non-aligned free pointer after the verifier call. -/
theorem copy (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+u))
    (near : f ≤ M.size) (upper : M.size ≤ f+63) (aligned : M.size%32=0)
    (hi : f≤40000) (af : (f+pad)%32=0) (small : pad<32)
    (lower : 228 ≤ s.data.length) (limit : s.data.length < 2^64)
    (adapter : cdw s 36 < 2^160) (dep : cdw s 100 < 2^160) (bit : cdw s 196 ≤ 1)
    (stack : S.length ≤ 24) (gas : 6000 ≤ G) :
    ∃ m g, G ≤ g+6000 ∧ m.size=f+192+pad ∧ Room m (f+192) u ∧
      Config.ProfileAt m f (Config.proposed s) ∧ SFunc.RunExact prog s
        (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S) M G) t_2f9c_c134
        (.returned (St b (Nat.toB256 f :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_2f9c_c134 (fun o => ∃ (m : Mem) (g : Nat), o = .returned (St b (Nat.toB256 f :: S) m g) ∧
        G ≤ g+6000 ∧ m.size = f+192+pad) by
    obtain ⟨_,⟨m,g,rfl,cost,size⟩,run⟩ := this
    obtain ⟨f',m',_,heq,r,p,_⟩ := Config.copy (u := u) ⟨f,room⟩
      (_root_.Blanc.Lift.Init.Member.erase_exact run)
    have eq : Nat.toB256 f :: S = Nat.toB256 f' :: S := congrArg Devm.stack heq
    have := r.high
    obtain rfl : f = f' := toB256_eq_of_lt (by omega) (by omega) (List.cons.inj eq).1
    obtain rfl : m = m' := congrArg Devm.memory heq
    exact ⟨_,_,cost,size,r,p,run⟩
  have push := fork.rules_push0
  have lo := room.low
  fpay 400
  fwalk 6
  fby rx_slt (v := 0) (by
    unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 192)
    omega) (by wroom)
  fwalk 3
  fby rx_bs (by decide)
  fwalk 4
  fby rx_callRet rfl (allocate room.free (by omega) aligned (by omega) (by wroom))
  fwalk 6
  onorm
  fby rx_callRet rfl (arg160 adapter (by wroom))
  fwalk 2
  have a := scratchSize (M := M) (i := 64) (w := Nat.toB256 (f+192)) (by omega)
  rowMove a -> a1 atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 40
  fwalk 8
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 120
  fwalk 7
  rw [show Sevm.dataWord s (Nat.toB256 36 + Bytes.toB256 [64]) = Nat.toB256 (cdw s 100) by onorm]
  fby rx_callRet rfl (arg160 dep (by wroom))
  refine rest a2 hi af small bit stack (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
