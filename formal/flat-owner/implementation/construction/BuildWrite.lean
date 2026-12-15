import FlatV.InitBeginHash
import FlatV.BuildState
import FlatV.BuildPlan

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open ProfileWrite
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile} {P : Outcome → Prop}

theorem build_write (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 832) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 832)
    (fields : Config.ProfileAt M 384 p) (reuse : p.oneTime = false)
    (rt : p.runtime < 2^256) (dr : p.dependencyRuntime < 2^256)
    (par : p.parameters < 2^256) (empty : ∀ j, words s b j = 0)
    (pin : Pinned b) (gas : 145000 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → Staged s c p pk 11 → m.size = 960 → Mem.Wf m →
      mword m 64 = Nat.toB256 960 → Plan m (profileHash p) pk → G ≤ g + 140000 →
      Reaches prog s (St c
        (Nat.toB256 767 :: Nat.toB256 (profileHash p) :: Nat.toB256 0 :: Nat.toB256 446 ::
         Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: Nat.toB256 452 :: tail p pk) m g)
        (.callNext 12 t_01be_c9) P) :
    Reaches prog s (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,Nat.toB256 384,
      Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M G) t_0110_c9 P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 200
  fwalk 4
  fwrite 0 memsz 832 fee 3
  fwalk 4
  fwrite 32 memsz 832 fee 3
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 832) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 1
  fread 384 memsz 832
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  onorm
  rw [scratch]
  fpay 60
  fwalk 19
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 3
  fread 416 memsz 832
  fwalk 7
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  fread 448 memsz 832
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 35
  fwalk 10
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 32
  fwalk 4
  fread 480 memsz 832
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 4
  fread 512 memsz 832
  fwalk 6
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 3
  fread 544 memsz 832
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 44
  fwalk 12
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  obtain ⟨_,a,r,de,h,ps,bit,ha,hd⟩ := fields
  simp only [mword,Nat.reduceAdd,reuse,Bool.false_eq_true,↓reduceIte] at a r de h ps bit
  onorm
  simp (disch := mem_disch) only [read_write_disj,a,r,de,h,ps,bit]
  onorm
  refine build_plan (p := p) (pk := pk) ?_ (by mem_disch) ?_ (by omega) ?_
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp
  intro m g sz wm fm pl cost
  refine rest _ m g ?_ ?_ sz wm fm pl (by omega)
  · unfold Pinned; simp only [hash_store,hash_load]; exact pin
  intro j
  unfold FlatSafeOwner.words at empty ⊢
  have a256 : p.adapter < 2^256 := by omega
  have d256 : p.dependency < 2^256 := by omega
  simp (disch := decide) only [profileAddressMask ha,profileAddressMask hd,sto_afterSstore,sto_afterSload,
    separate,base,Nat.reduceEqDiff,↓reduceIte,empty,packedZero,Nat.zero_mod,
    Nat.mod_eq_of_lt a256,Nat.mod_eq_of_lt d256,Nat.mod_eq_of_lt rt,
    Nat.mod_eq_of_lt dr,Nat.mod_eq_of_lt par]
  simp only [FlatSafeOwner.Init.cells,List.drop_succ_cons,List.drop_zero,lookupCons,reuse,
    Bool.false_eq_true,↓reduceIte,List.lookup_nil,Option.getD_none]

end Blanc.Lift.Init.Member
