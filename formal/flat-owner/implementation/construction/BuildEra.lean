import FlatV.InitBeginHash
import FlatV.BuildState

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct planWord)
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile} {P : Outcome → Prop}

theorem build_era (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1088) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1088)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (pin : Pinned b) (room : S.length ≤ 12) (gas : 55000 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → Staged s c p pk 9 → m.size = 1248 →
      Mem.Wf m → mword m 64 = Nat.toB256 1248 → Plan m (profileHash p) pk → G ≤ g+50000 →
      Reaches prog s (St c (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
        Nat.toB256 1248 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m g) (tailAt 96 t_035a_c13) P) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  have zero := stored.fresh (n := 10) (j := 0) (x := 1) dis rfl
  fpay 20
  fwalk 2
  fby rx_mloadN (i' := 832) rfl size (by decide) (by decide) plan.era (by wroom)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 60
  fwalk 19
  onorm
  rw [zero]
  simp only [lowBit,List.set]
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 400
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 7
  fwrite 1120 memsz 1088 fee 9
  fwalk 3
  fread 864 memsz 1152
  fwalk 9
  fwrite 1152 memsz 1152 fee 6
  fwalk 2
  fread 896 memsz 1184
  fwalk 7
  fwrite 1184 memsz 1184 fee 6
  fwalk 2
  fread 928 memsz 1216
  fwalk 3
  fwrite 1216 memsz 1216 fee 6
  fwalk 4
  fread 64 memsz 1248
  have ⟨_,row,profile,material⟩ := plan
  unfold mword at row profile material fp
  onorm
  simp (disch := mem_disch) only [read_write_disj,row,profile,material,fp]
  onorm
  fwalk 7
  fwrite 1088 memsz 1248 fee 3
  fwalk 2
  fwrite 64 memsz 1248 fee 3
  fwalk 1
  fread 1088 memsz 1248
  mem_simp
  fwalk 4
  fby rx_keccakN (i' := 1120) (sz' := 128) (n := 1248) (c := 54) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  onorm
  simp (disch := mem_disch) only [List.set,read_write_word,read_write_disj,
    read128,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc]
  refine rest _ _ _ ?_ ?_ ?_ (by mem_disch) ?_ (plan.kept (free := 1088) (by decide) ?_) (by omega)
  · unfold Pinned; simp only [hash_store,hash_load]; exact pin
  · have st := stored.add (d := afterSstore s (afterSload s b (Nat.toB256 0))
        (Nat.toB256 0) (Nat.toB256 1)) (n := 10) (j := 0) (x := 1) rfl (by
          intro i; rw [sto_afterSstore,sto_afterSload]; rfl)
    refine st.add (n := 9) (j := 1) (x := planWord (firstPlan (profileHash p) pk)) rfl ?_
    intro j
    rw [sto_afterSstore,Nat.mod_eq_of_lt (Hk_lt _)]
    simp only [planWord,firstPlan,rowId,Nat.zero_mul,Nat.zero_add]
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
