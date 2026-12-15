import FlatV.CatalogFinish

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem other {k j : Nat} (v : B256) (sep : j % 2^256 ≠ k % 2^256) :
    words s (afterSstore s (afterSload s b (Nat.toB256 k)) (Nat.toB256 k) v) j = words s b j := by
  rw [← toB256_toNat v]
  simp only [words,sto_afterSstore,sto_afterSload,ite_eq_right sep]

/-- The retirement path touches only the selected profile's tombstone.
Its scratch writes leave the allocator and the memory size unchanged. -/
theorem retire (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f 1152) (lo : f ≤ M.size) (aligned : M.size%32=0)
    (stack : S.length ≤ 4) (gas : 30000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g,
      (∀ j, j % 2^256 ≠ mapSlot id 6 % 2^256 → words s u j = words s b j) →
      (∀ a, u.getCode a = b.getCode a) → Room m f 1152 → m.size = M.size → G ≤ g+30000 →
      Reaches prog s (St u (Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_0678_c3 P) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_0641_c84 P := by
  have push := fork.rules_push0
  have low := room.low
  have enough : 96 ≤ M.size := by omega
  obtain ⟨sz,mem,_⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 6) room enough
  simp only [Config.args,List.cons_append,List.nil_append]
  fpay 120
  fwalk 4
  scratch0 aligned, enough
  fwalk 2
  scratch32 aligned, enough
  fwalk 2
  scratchK aligned, enough, id, 6
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 5
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  exact tail _ _ _ (fun _ sep => other _ sep)
    (fun a => (code_store _ _ _ _ a).trans (code_load _ _ _ a)) mem sz (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
