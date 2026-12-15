import FlatV.DigestMemory
import FlatV.LiveRowWrite
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {G f δ op : Nat}
  {dom z body stamp tag : B256} {S : List B256}

private theorem role (valid : op < 7) (stack : S.length ≤ 60) :
    SFunc.RunExact prog s (St b (Nat.toB256 op :: tag :: S) M (G+34)) t_3568_c151
      (.returned (St b S M G)) := by
  owalk 5
  refine rx_branchTo_succ (g := t_1e94_c38) (by onorm; omega) rfl ?_
  owalk 2
  exact rx_ret

private def Packed (b : Devm) (S : List B256) (gas f δ : Nat) (o : Outcome) : Prop :=
  ∃ (m : Mem) (g : Nat), gas ≤ g+1800 ∧ m.size = f+192+δ ∧ Mem.Wf m ∧
    mword m 64 = Nat.toB256 f ∧ o = .returned (St b (Nat.toB256 (f+192) :: S) m g)

private theorem pack (size : M.size = f+δ) (wf : Mem.Wf M)
    (low : 128 ≤ f) (hi : f+192 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (valid : op < 7) (gas : 1800 ≤ G)
    (fp : mword M 64 = Nat.toB256 f) (stack : S.length ≤ 42) :
    Reaches prog s (St b (Nat.toB256 (f+32) :: body :: stamp :: z :: Nat.toB256 op :: dom ::
      tag :: S) M G) t_359d_c150 (Packed b S G f δ) := by
  fpay 20
  fwalk 3
  rowMove size -> sz1 atIndex (f+32) withSize (f+64+δ) padding δ
  fpay 80
  fwalk 6
  fby rx_callRet rfl (role valid (by wroom))
  fwalk 5
  rowMove sz1 -> sz2 atIndex (f+64) withSize (f+96+δ) padding δ
  fpay 20
  fwalk 6
  rowMove sz2 -> sz3 atIndex (f+96) withSize (f+128+δ) padding δ
  fpay 20
  fwalk 4
  rowMove sz3 -> sz4 atIndex (f+128) withSize (f+160+δ) padding δ
  fpay 20
  fwalk 4
  rowMove sz4 -> sz5 atIndex (f+160) withSize (f+192+δ) padding δ
  fpay 32
  fwalk 8
  refine ⟨_,?_,rx_ret⟩
  onorm
  refine ⟨_,_,by omega,sz5,by mem_disch,?_,rfl⟩
  unfold mword
  mem_simp
  exact fp

private def FinalWord (b : Devm) (S : List B256) (gas f δ : Nat) (o : Outcome) : Prop :=
  ∃ (m : Mem) (word : B256), m.size = f+192+δ ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+192) ∧
    o = .returned (St b (word :: S) m gas)

private theorem finish (size : M.size = f+192+δ) (wf : Mem.Wf M)
    (low : 128 ≤ f) (hi : f+192 ≤ 65536) (al : (f+δ)%32=0)
    (fp : mword M 64 = Nat.toB256 f) (stack : S.length ≤ 36) :
    Reaches prog s (St b (Nat.toB256 (f+192) :: Nat.toB256 0 :: body :: z :: Nat.toB256 op ::
      tag :: S) M (G+137)) t_17ba_c139 (FinalWord b S G f δ) := by
  have align : (f+192+δ)%32=0 := by omega
  have sz1 : (M.write f (Nat.toB256 160).toBytes).size = f+192+δ :=
    Mem.size_write_word_of_le size (by omega)
  have sz2 : ((M.write f (Nat.toB256 160).toBytes).write 64 (Nat.toB256 (f+192)).toBytes).size =
      f+192+δ := Mem.size_write_word_of_le sz1 (by omega)
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size align (by omega) fp (by wroom)
  fwalk 6
  rw [show Nat.toB256 (f+192) - Nat.toB256 f - Bytes.toB256 [32] = Nat.toB256 160 by
    change _ - Nat.toB256 32 = _
    rw [sub_eq,sub_eq]
    apply B256.toNat_inj
    rw [toNat_toB256',toNat_toB256']
    omega]
  fby rx_mstoreN (i' := f) (c := 3) (M' := M.write f (Nat.toB256 160).toBytes)
    (by onorm) size (by rw [memExtSize_of_le align (by omega),Nat.sub_self]) rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := f+192+δ) (c := 3)
    (M' := (M.write f (Nat.toB256 160).toBytes).write 64 (Nat.toB256 (f+192)).toBytes)
    rfl sz1 (by rw [memExtSize_of_le align (by omega),Nat.sub_self]) rfl
  fwalk 1
  fby rx_mloadN (i' := f) (v := Nat.toB256 160) (by onorm) sz2 align (by omega)
    (by mem_simp) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := f+32) (sz' := 160) (c := 60)
    (by onorm; omega) rfl sz2 align (by omega) rfl rfl (by wroom)
  fwalk 7
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,sz2,by mem_disch,?_,rfl⟩
  unfold mword
  mem_simp

theorem digestPack {i : Nat} (size : M.size = i+320+δ) (wf : Mem.Wf M)
    (low : 128 ≤ i) (hi : i+320+192 ≤ 65536) (al : (i+δ)%32=0) (small : δ<32)
    (valid : op < 7) (gas : 2000 ≤ G)
    (fp : mword M 64 = Nat.toB256 (i+320)) (stack : S.length ≤ 32) :
    ∃ (m : Mem) (word : B256) (g : Nat), G ≤ g+2000 ∧ m.size = i+320+192+δ ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 (i+320+192) ∧
      SFunc.RunExact prog s (St b (Nat.toB256 i :: z :: Nat.toB256 op :: dom ::
        Nat.toB256 0 :: body :: z :: Nat.toB256 op :: tag :: S) M G)
        t_17a1_c139 (.returned (St b (word :: S) m g)) := by
  obtain ⟨_,⟨m,h,cost,sz,wm,fm,rfl⟩,packed⟩ :=
    pack (s := s) (b := b) (G := G-57) (f := i+320) (δ := δ)
      (body := body) (z := z) (dom := dom) (stamp := mword M (i+32)) (tag := Nat.toB256 6074)
      (S := Nat.toB256 0 :: body :: z :: Nat.toB256 op :: tag :: S)
      size wf (by omega) hi (by omega) small valid (by omega) fp (by wroom)
  obtain ⟨_,⟨m',word,sz',wm',fm',rfl⟩,done⟩ := finish (s := s) (b := b) (G := h-137)
    (op := op) (body := body) (z := z) (tag := tag) (S := S)
    sz wm (by omega) hi (by omega) fm (by wroom)
  rw [Nat.sub_add_cancel (by omega : 137 ≤ h)] at done
  refine ⟨m',word,h-137,by omega,sz',wm',fm',?_⟩
  rw [show G = G-57+57 by omega]
  owalk 3
  refine rx_mloadN (i' := i+32) (v := mword M (i+32)) (by onorm;omega) size (by omega)
    (by omega) rfl (by wroom) ?_
  owalk 2
  refine rx_mloadN (i' := 64) rfl size (by omega) (by omega) fp (by wroom) ?_
  owalk 10
  onorm
  rw [Nat.add_comm 32 (i+320)]
  exact rx_callRet rfl packed done

end Blanc.Lift.FlatSafeOwner.Live
