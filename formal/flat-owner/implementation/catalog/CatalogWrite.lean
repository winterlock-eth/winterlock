import FlatV.CatalogWriteProfile
import FlatV.CatalogFinish

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem other {k j : Nat} (v : B256) (sep : j % 2^256 ≠ k % 2^256) :
    words s (afterSstore s (afterSload s (afterSload s b (Nat.toB256 0))
      (Nat.toB256 k)) (Nat.toB256 k) v) j = words s b j := by
  rw [← toB256_toNat v]
  simp only [words,sto_afterSstore,sto_afterSload,ite_eq_right sep]

private theorem admitProfile (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f 1152) (lo : f ≤ M.size) (aligned : M.size%32=0)
    (stack : S.length ≤ 4) (gas : 35000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g,
      (∀ j, j % 2^256 ≠ mapSlot id 5 % 2^256 → words s u j = words s b j) →
      (∀ a, u.getCode a = b.getCode a) → Room m f 1152 → m.size = M.size → G ≤ g+35000 →
      Reaches prog s (St u (Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_0678_c3 P) :
    Reaches prog s (St b (Nat.toB256 (mapSlot id 4) :: Nat.toB256 36 ::
      Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_05f4_c2 P := by
  have push := fork.rules_push0
  have low := room.low
  have enough : 96 ≤ M.size := by omega
  obtain ⟨sz,mem,_⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 5) room enough
  simp only [Config.args,List.cons_append,List.nil_append]
  fpay 30
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 2
  scratch0 aligned, enough
  fwalk 2
  scratch32 aligned, enough
  fwalk 3
  scratchK aligned, enough, id, 5
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 11
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 11
  fwalk 1
  fby rx_jump (fs := prog) (j := 3) (g := t_0678_c3) rfl
  refine tail _ _ _ (fun _ sep => other _ sep) ?_ mem sz (by omega)
  intro a
  simp only [code_store,code_load]

/-- Enabling a profile writes the six descriptor slots and its admission.
The caller supplies the manager check for the resulting storage. -/
theorem enableWrite (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f 1152) (lo : f ≤ M.size) (aligned : M.size%32=0)
    (adapter : cdw s 36 < 2^160) (dep : cdw s 100 < 2^160) (bit : cdw s 196 ≤ 1)
    (stack : S.length ≤ 4) (gas : 220000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g,
      (∀ j, j % 2^256 ≠ mapSlot id 5 % 2^256 →
        (∀ i, i < 6 → j % 2^256 ≠ (mapSlot id 4+i) % 2^256) → words s u j = words s b j) →
      (∀ a, u.getCode a = b.getCode a) → Room m f 1152 → m.size = M.size → G ≤ g+220000 →
      Reaches prog s (St u (Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_0678_c3 P) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_05db_c2 P := by
  have push := fork.rules_push0
  have low := room.low
  have enough : 96 ≤ M.size := by omega
  obtain ⟨sz,mem,_⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 4) room enough
  obtain ⟨c,h,paid,same,code,run⟩ := storeProfile (G := G-95) (b := b) (k := mapSlot id 4)
    (tag := Nat.toB256 1524) (S := Nat.toB256 (mapSlot id 4) :: Nat.toB256 36 ::
      Nat.toB256 id :: (Config.args s ++ tag :: S)) fork write mem adapter dep bit
    (by simp only [Config.args,List.length_append,List.length_cons,List.length_nil]; omega)
    (by omega)
  rw [show G = G-95+95 by omega]
  simp only [Config.args,List.cons_append,List.nil_append]
  fwalk 4
  scratch0 aligned, enough
  fwalk 2
  scratch32 aligned, enough
  fwalk 2
  scratchK aligned, enough, id, 4
  fwalk 6
  fby rx_callRet rfl run
  refine admitProfile fork write mem (by omega) (by omega) stack (by omega) ?_
  intro u m g other code' sp size cost
  exact tail u m g (fun j a d => (other j a).trans (same j d))
    (fun a => (code' a).trans (code a)) sp (size.trans sz) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
