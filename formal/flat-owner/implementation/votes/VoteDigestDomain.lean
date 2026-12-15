import FlatV.VoteDigestFinal
namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
    {z ptr flag caller tag : B256} {S : List B256} {P : Outcome → Prop}

private theorem domainEnd (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (size : M.size = 256)
    (stack : S.length ≤ 24) (gas : 300 ≤ G)
    (tail : ∀ (m : Mem) g (hash : B256), G ≤ g+300 → g ≤ G → Mem.Wf m → m.size = 256 →
      mword m 64 = Nat.toB256 256 →
      Reaches prog s (St b (Nat.toB256 9739 :: flag :: 0 :: hash :: 0 ::
        z :: ptr :: flag :: caller :: tag :: S) m g) (.branch t_25af_c146 t_260b_c146) P) :
    Reaches prog s (St b (Nat.toB256 128 :: z :: ptr :: flag :: caller :: tag :: S)
      M G) (tailAt 24 t_253b_c146) P := by
  have push := fork.rules_push0
  fpay 300
  fwalk 7
  fby rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 6
  digestStore 128, 256, 3, size
  fwalk 2
  digestStore 64, 256, 3, size
  fwalk 1
  digestLength 128, 96, 256, size
  fwalk 3
  digestHash 160, 96, 256, 48, size
  fwalk 5
  refine tail _ _ _ (by omega) (by omega) (by mem_disch) (by digestSize size) ?_
  unfold mword
  rw [read_write_self (by mem_disch) (B256.length_toBytes _).symm]
  exact B256.toB256_toBytes _

private theorem store {i v : B256} {j : Nat} {f : SFunc} (offset : i.toNat = j)
    (aligned : M.size % 32 = 0) (endWord : j+32 ≤ 65536) (near : j+32 ≤ M.size+672)
    (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → g ≤ G → Reaches prog s (St b S (M.write j v.toBytes) g) f P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have hc := write_cost aligned (by omega) near
  refine Reaches.pay _ (hc.trans gas) fun g eq => ?_
  exact Reaches.back (fun _ h => rx_mstoreN offset rfl rfl rfl h) (k g (by omega) (by omega))

theorem digestDomain (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (aligned : M.size%32=0)
    (lo : 96 ≤ M.size) (hi : M.size ≤ 256) (stack : S.length ≤ 24) (gas : 2000 ≤ G)
    (tail : ∀ (m : Mem) g (hash : B256), G ≤ g+2000 → g ≤ G → Mem.Wf m → m.size = 256 →
      mword m 64 = Nat.toB256 256 →
      Reaches prog s (St b (Nat.toB256 9739 :: flag :: 0 :: hash :: 0 ::
        z :: ptr :: flag :: caller :: tag :: S) m g) (.branch t_25af_c146 t_260b_c146) P) :
    Reaches prog s (St b (z :: ptr :: flag :: caller :: tag :: S) M G) t_253b_c146 P := by
  have chain := rules_chainid fork
  fpay 30
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl rfl aligned lo fp (by wroom)
  fwalk 4
  refine store (j := 160) rfl aligned (by decide) (by omega) (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 7
  refine store (j := 192) rfl (write_aligned aligned _ _) (by decide)
    (by omega) (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 6
  refine store (j := 224) rfl (write_aligned (write_aligned aligned _ _) _ _)
    (by decide) (by omega) (by omega) fun _ _ _ => ?_
  refine domainEnd fork (by mem_disch) ?_ ?_ stack (by omega) ?_
  · unfold mword; mem_simp; exact fp
  · simp only [Mem.size_write_word_at,Nat.reduceAdd,show ceil32 192 = 192 by decide,
      show ceil32 224 = 224 by decide,show ceil32 256 = 256 by decide]
    split_ifs <;> omega
  intro m g hash paidBound upper
  exact tail m g hash (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
