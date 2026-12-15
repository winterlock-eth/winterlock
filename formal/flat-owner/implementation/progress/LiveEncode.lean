import FlatV.LiveEncodeBound

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Arguments Forward
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat}
    {dep params key digest idx height ptr len tag : B256} {S : List B256} {P : Outcome → Prop}

private theorem header {i v : B256} {n j : Nat} {tail : SFunc} (win : Window M n)
    (offset : i.toNat = j) (start : n ≤ j) (near : j ≤ n+36) (hi : j+32 ≤ 65536)
    (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → Window (M.write i.toNat v.toBytes) (j+32) →
      Reaches prog s (St b S (M.write i.toNat v.toBytes) g) tail P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) tail) P := by
  refine Reaches.write rfl win.aligned (by omega) (by have := win.lo; omega) gas
    fun g paid => k g paid (win.word (by omega) (by omega))

private theorem copyTail (fork : CoveredFork s.benvStat.fork)
    (hi : f ≤ 50000) (bound : len.toNat ≤ 32768) (stack : S.length ≤ 80)
    (win : Window M (f+292)) (gas : 15200 ≤ G)
    (tail : ∀ g, G ≤ g+15200 → P (.returned (St b (endOfArgs (Nat.toB256 (f+36)) len :: S)
      ((M.write (Nat.toB256 (f+36) + Nat.toB256 256).toNat (s.data.sliceD ptr.toNat len.toNat 0)).write
        (Nat.toB256 256 + (len + Nat.toB256 (f+36))).toNat (Nat.toB256 0).toBytes) g))) :
    Reaches prog s (St b ((Nat.toB256 (f+36) + Nat.toB256 256) :: ptr :: len ::
      Nat.toB256 (f+36) :: len :: ptr :: height :: idx :: digest :: key :: params :: dep :: tag :: S) M G)
      (tailAt 50 t_371b_c107) P := by
  let c := copyCharge M.size (f+292) len.toNat
  let n := memExtSize M.size (f+292) len.toNat
  let t := padCharge n (f+292+len.toNat)
  let g := G - (c+t+84)
  have pay : c+t ≤ 15100 := charges hi win bound
  have offset : (Nat.toB256 (f+36) + Nat.toB256 256).toNat = f+292 := by onorm
  have push := fork.rules_push0
  refine ⟨_,tail g (by unfold g; omega),?_⟩
  rw [show G = g+52+t+32+c by unfold g; omega]
  refine rx_calldatacopy (c := c) ?_ rfl ?_
  · rw [St.extCost_eq rfl,offset]; rfl
  owalk 11
  refine rx_mstoreN (i' := (Nat.toB256 256 + (len + Nat.toB256 (f+36))).toNat)
    (n := n) (c := t) rfl ?_ ?_ rfl ?_
  · rw [offset]
    exact Mem.size_write_of_size rfl win.aligned (sliceD_length _ _ _ _)
  · rw [padIndex hi bound]; rfl
  owalk 17
  exact rx_ret

private theorem encode_walk (fork : CoveredFork s.benvStat.fork)
    (hi : f ≤ 50000) (win : Window M f) (bound : len.toNat ≤ 32768)
    (stack : S.length ≤ 80) (gas : 22000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (f+36) :: len :: ptr :: height :: idx :: digest ::
      key :: params :: dep :: tag :: S) M G) t_371b_c107
      (fun o => ∃ g, G ≤ g+22000 ∧ o = .returned (St b (endOfArgs (Nat.toB256 (f+36)) len :: S)
        (encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len) g)) := by
  fpay 20
  fwalk 5
  refine header (j := f+36) win (by onorm) (by omega) (by omega) (by omega) (by omega) fun _ _ a => ?_
  fpay 20
  fwalk 4
  refine header (j := f+68) a (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a1 => ?_
  fpay 20
  fwalk 4
  refine header (j := f+100) a1 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a2 => ?_
  fpay 20
  fwalk 4
  refine header (j := f+132) a2 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a3 => ?_
  fpay 20
  fwalk 6
  refine header (j := f+164) a3 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a4 => ?_
  fpay 20
  fwalk 6
  refine header (j := f+196) a4 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a5 => ?_
  fpay 20
  fwalk 4
  refine header (j := f+228) a5 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a6 => ?_
  fpay 20
  fwalk 4
  refine header (j := f+260) a6 (by onorm) le_rfl (by omega) (by omega) (by omega) fun _ _ a7 => ?_
  fpay 20
  fwalk 5
  refine copyTail fork hi bound stack a7 (by omega) ?_
  intro g paid
  exact ⟨g,by omega,rfl⟩

/-- Encode all eight words and the actual proof slice for any free pointer
in range. The zero write can extend up to 63 bytes beyond the ABI payload. -/
theorem encode (fork : CoveredFork s.benvStat.fork) (_low : 128 ≤ f) (hi : f ≤ 50000)
    (size : f ≤ M.size) (upper : M.size ≤ f+31) (aligned : M.size%32=0)
    (bound : len.toNat ≤ 32768) (stack : S.length ≤ 80) (gas : 22000 ≤ G) :
    let m := encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len
    let endPtr := endOfArgs (Nat.toB256 (f+36)) len
    ∃ g, G ≤ g+22000 ∧ m.size%32=0 ∧ endPtr.toNat ≤ m.size ∧ m.size ≤ f+33200 ∧
      m.size ≤ endPtr.toNat+63 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (f+36) :: len :: ptr :: height :: idx :: digest ::
        key :: params :: dep :: tag :: S) M G) t_371b_c107 (.returned (St b (endPtr :: S) m g)) := by
  obtain ⟨_,⟨g,paid,rfl⟩,run⟩ := encode_walk (b := b) (tag := tag) (dep := dep) (params := params)
    (key := key) (digest := digest) (idx := idx) (height := height) (ptr := ptr)
    fork hi ⟨size,upper,aligned⟩ bound stack gas
  obtain ⟨lo,up,al⟩ := encoded_window (s := s) (dep := dep) (params := params) (key := key)
    (digest := digest) (idx := idx) (height := height) (ptr := ptr) hi size upper aligned bound
  refine ⟨g,paid,al,?_,by omega,?_,run⟩
  all_goals rw [end_word f len bound,toNat_toB256']; unfold pad; omega

end Blanc.Lift.FlatSafeOwner.Live
