import FlatV.BuildState

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct)
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile} {P : Outcome → Prop}

theorem hash_log (b : Devm) (l : Log) (a : Adr) : extHash (b.addLog l) a = extHash b a := rfl

theorem build_admit (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1248) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1248)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 8) (dis : Distinct s p pk)
    (pin : Pinned b) (room : S.length ≤ 12) (gas : 36000 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → Staged s c p pk 7 → m.size = 1280 →
      Mem.Wf m → mword m 64 = Nat.toB256 1248 → Plan m (profileHash p) pk → G ≤ g+35000 →
      Reaches prog s (St c (Nat.toB256 832 :: Nat.toB256 1231 :: Nat.toB256 0 :: Nat.toB256 1239 ::
        Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m g) (tailAt 172 t_0359_c13) P) :
    Reaches prog s (St b (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
      Nat.toB256 1248 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) (tailAt 96 t_0359_c13) P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  have era : sto b s.currentTarget 0 = 1 := stored 0
  have zero := stored.fresh (n := 7) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) dis rfl
  fpay 8
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 3
  fby rx_mloadN (i' := 896) rfl size (by decide) (by decide) plan.profile (by wroom)
  fwalk 1
  fwrite 0 memsz 1248 fee 3
  fwalk 3
  fwrite 32 memsz 1248 fee 3
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 1248) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 1
  onorm
  rw [scratch,era]
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 60
  fwalk 17
  onorm
  simp only [zero,List.set]
  simp only [lowBit]
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 3
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 3200
  fwalk 7
  fby rx_log3In (i' := 1248) (sz' := 0) (n := 1248) (c := 1500) write rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl
  fwalk 4
  fread 896 memsz 1248
  fwalk 1
  fread 64 memsz 1248
  unfold mword at fp
  mem_simp
  rw [fp]
  fwalk 2
  fwrite 1248 memsz 1248 fee 7
  fwalk 5
  fread 64 memsz 1280
  mem_simp
  rw [fp]
  fwalk 4
  fby rx_log2In (i' := 1248) (sz' := 32) (n := 1280) (c := 1381) write rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl
  fwalk 3
  fread 864 memsz 1280
  fwalk 4
  have row := plan.row
  unfold mword at row
  onorm
  mem_simp
  rw [row]
  refine rest _ _ _ ?_ ?_ ?_ (by mem_disch) ?_ (plan.kept (free := 1248) (by decide) ?_) (by omega)
  · unfold Pinned; simp only [hash_log,hash_store,hash_load]; exact pin
  · refine stored.add (n := 7) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) rfl ?_
    intro i
    simp only [sto_addLog,sto_afterSload,sto_afterSstore]
    rfl
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp; exact fp
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
