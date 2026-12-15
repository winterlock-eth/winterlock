import FlatV.UpdateCopyRest
import FlatV.CatalogBeginArg

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad u G off : Nat} {tag : B256}
    {S : List B256}

/-- Unpack a six-word candidate, retaining all previously allocated objects. -/
theorem copy (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+u))
    (near : f ≤ M.size+32) (upper : M.size ≤ f+63) (aligned : M.size%32=0)
    (hi : f≤80000) (af : (f+pad)%32=0) (small : pad<32)
    (lower : off+192 ≤ s.data.length) (limit : s.data.length < 2^64)
    (fits : Fits s off) (stack : S.length ≤ 24) (gas : 6000 ≤ G) :
    ∃ m g, G ≤ g+6000 ∧ m.size=f+192+pad ∧ Room m (f+192) u ∧ Keeps M m f ∧
      KeyAt s m f off ∧ SFunc.RunExact prog s
        (St b (Nat.toB256 off :: Nat.toB256 s.data.length :: tag :: S) M G) t_3497_c97
        (.returned (St b (Nat.toB256 f :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 off :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3497_c97 (fun o => ∃ (d : Devm), o = .returned d ∧
        G ≤ d.gasLeft+6000 ∧ d.memory.size = f+192+pad) by
    obtain ⟨_,⟨d,rfl,cost,size⟩,run⟩ := this
    obtain ⟨m,g,rfl,_,h⟩ := Edit.copy (n := u) room.free (_root_.Blanc.Lift.Init.Member.erase_exact run)
    obtain ⟨fields,r,k⟩ := h room
    exact ⟨_,_,cost,size,r,k,fields,run⟩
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
  fby rx_callRet rfl (Catalog.allocate room.free (by omega) aligned hi (by wroom))
  fwalk 4
  have a := scratchSize (M := M) (i := 64) (w := Nat.toB256 (f+192)) (by omega)
  rowMove a -> a1 atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 40
  fwalk 8
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 120
  fwalk 7
  rw [show Sevm.dataWord s (Nat.toB256 off + Bytes.toB256 [64]) = Nat.toB256 (keyWord s off 64)
    by unfold keyWord; onorm]
  fby rx_callRet rfl (Catalog.arg160 fits.account (by wroom))
  refine copyRest a2 hi af small (by omega) fits stack (by omega) (by omega)

theorem endArg (limit : s.data.length < 2^64) :
    Nat.toB256 68 + (Nat.toB256 s.data.length - Nat.toB256 68) = Nat.toB256 s.data.length := by
  rw [sub_eq,add_eq,←toB256_mod (68 + _)]
  congr 1
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
