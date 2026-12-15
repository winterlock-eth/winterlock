import FlatV.VoteDigestFinal
namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G limit : Nat} {tag : B256} {S : List B256}

private theorem txCopy {data typ : B256}
    (fork : CoveredFork s.benvStat.fork) (size : M.size = 256)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256) (stack : S.length ≤ 40) :
    ∃ (m : Mem), Mem.Wf m ∧ m.size = 672 ∧ mword m 64 = Nat.toB256 256 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 288 :: Nat.toB256 320 :: data :: typ :: tag :: S)
        M (G+138)) t_395e_c157 (.returned (St b (Nat.toB256 640 :: S) m G)) := by
  have push := fork.rules_push0
  let m1 := M.write 288 typ.toBytes
  let m2 := m1.write 320 (s.data.sliceD data.toNat 320 0)
  let m := m2.write 640 (0 : B256).toBytes
  have size1 : m1.size = 320 := by unfold m1; digestSize size
  have size2 : m2.size = 640 :=
    Mem.size_write_of_size size1 (by decide) (sliceD_length _ _ _ _)
  refine ⟨m,?_,?_,?_,?_⟩
  · unfold m m2 m1; mem_disch
  · unfold m; digestSize size2
  · unfold mword m m2 m1; mem_simp; exact fp
  owalk 3
  refine rx_mstoreN (i' := 288) (M' := m1) (c := 9) rfl size rfl rfl ?_
  owalk 5
  refine rx_calldatacopy (c := 63) (M' := m2) ?_ rfl ?_
  · rw [St.extCost_eq size1]; rfl
  owalk 7
  refine rx_mstoreN (i' := 640) (M' := m) (c := 6) rfl size2 rfl rfl ?_
  owalk 4
  exact rx_ret

private theorem applyCopy {data typ next : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (size : M.size = 256)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256) (stack : S.length ≤ 40)
    (tail : ∀ m : Mem, Mem.Wf m → m.size = 672 → mword m 64 = Nat.toB256 256 →
      Reaches prog s (St b (Nat.toB256 640 :: S) m G) t_25f0_c146 P) :
    Reaches prog s (St b (next :: Nat.toB256 288 :: Nat.toB256 320 :: data :: typ :: tag :: S)
      M (G+146)) (.callNext 157 t_25f0_c146) P := by
  obtain ⟨m,mw,sz,free,run⟩ := txCopy (b := b) (data := data) (typ := typ) (tag := tag)
    (G := G) fork size wf fp stack
  obtain ⟨o,h,done⟩ := tail m mw sz free
  exact ⟨o,h,rx_callRet rfl run done⟩

private theorem txEnd {dom ptr flag caller z : B256}
    (size : M.size = 672) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256)
    (stack : S.length ≤ 24) (gas : 1000 ≤ G) (spent : limit ≤ G+18000) (upper : G ≤ limit) :
    Reaches prog s (St b (Nat.toB256 640 :: 0 :: dom :: 0 :: z :: ptr :: flag :: caller :: tag :: S)
      M G) t_25f0_c146 (Finished limit 738) := by
  fpay 300
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 256) (i' := 64) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 6
  digestStore 256, 672, 3, size
  fwalk 2
  digestStore 64, 672, 3, size
  fwalk 1
  digestLength 256, 352, 672, size
  fwalk 3
  digestHash 288, 352, 672, 96, size
  fwalk 1
  fby rx_jump (fs := prog) (j := 44) (g := t_266c_c44) rfl
  refine finalHash (f := 640) (.inr ⟨rfl,by digestSize size⟩)
    (by mem_disch) ?_ stack (by omega) (by omega) (by omega)
  unfold mword
  rw [read_write_self (by mem_disch) (B256.length_toBytes _).symm]
  exact B256.toB256_toBytes _

theorem digestTx {dom caller : B256}
    (fork : CoveredFork s.benvStat.fork) (hs : Sign.size s < 2^64) (fits : 384 ≤ Sign.size s)
    (size : M.size = 256) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256)
    (stack : S.length ≤ 24) (gas : 2000 ≤ G) (spent : limit ≤ G+17000) (upper : G ≤ limit) :
    Reaches prog s (St b (0 :: dom :: 0 :: Nat.toB256 (Sign.size s) ::
      Nat.toB256 (Sign.pos s) :: Nat.toB256 0 :: caller :: tag :: S)
      M G) t_25af_c146 (Finished limit 738) := by
  fpay 500
  fwalk 7
  fby rx_callRet rfl (cut (ptr := Sign.pos s) (a := 64) (z := 384)
    fork (by wroom) (by decide) fits hs)
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 256) (i' := 64) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 8
  refine applyCopy fork size wf fp (by wroom) ?_
  intro m mw sz free
  exact txEnd sz mw free stack (by omega) (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
