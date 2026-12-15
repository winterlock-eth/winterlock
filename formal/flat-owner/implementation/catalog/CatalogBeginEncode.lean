import FlatV.CatalogBeginArg

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag fmt : B256}
    {S : List B256}

local macro "storeAt " j:num "," n:num "," c:num "," sz:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $j) (n := $n) (c := $c) rfl
    (by have hs := $sz; simp only [Mem.size_write_word_at,hs]; decide) rfl rfl)

local macro "loadAt " j:num "," n:num "," sz:term "," m:term : tactic => `(tactic|
  fby rx_mloadN (i' := $j) (n := $n) (v := mword $m $j) rfl
    (by have hs := $sz; simp only [Mem.size_write_word_at,hs]; decide) (by decide) (by decide)
    (by unfold mword; mem_simp) (by wroom))

theorem encode (size : M.size = 1152) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1152)
    (stack : S.length ≤ 24) (gas : 2000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 1184 :: Nat.toB256 960 :: fmt :: tag :: S) M G) t_35d1_c148
      (fun o => ∃ (m : Mem) (g : Nat), o = .returned (St b (Nat.toB256 1408 :: S) m g) ∧
        G ≤ g+2000 ∧ m.size = 1408 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 1152) := by
  fpay 400
  fwalk 3
  fby rx_mstoreN (i' := 1184) (n := 1152) (c := 9) rfl size rfl rfl
  fwalk 10
  loadAt 960, 1216, size, M
  fwalk 2
  storeAt 1216, 1216, 6, size
  fwalk 3
  loadAt 992, 1248, size, M
  fwalk 3
  storeAt 1248, 1248, 7, size
  fwalk 4
  loadAt 1024, 1280, size, M
  fwalk 4
  storeAt 1280, 1280, 6, size
  fwalk 3
  loadAt 1056, 1312, size, M
  fwalk 3
  storeAt 1312, 1312, 6, size
  fwalk 3
  loadAt 1088, 1344, size, M
  fwalk 3
  storeAt 1344, 1344, 6, size
  fwalk 3
  loadAt 1120, 1376, size, M
  fwalk 5
  storeAt 1376, 1376, 6, size
  fwalk 2
  fby rx_jump (j := 5) (g := t_0722_c5) rfl
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,rfl,?_,?_,?_,?_⟩
  · omega
  · simp only [Mem.size_write_word_at,size]; decide
  · mem_disch
  · unfold mword; mem_simp; exact fp

end Blanc.Lift.FlatSafeOwner.Live.Catalog
