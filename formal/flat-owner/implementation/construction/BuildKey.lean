import FlatV.BuildState
import FlatV.InitBeginRoot

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {G id pk : Nat} {S : List B256} {P : Outcome → Prop}

private theorem reserve (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1280) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1248)
    (room : S.length ≤ 24) (gas : 200 ≤ G)
    (rest : ∀ (m : Mem) g, m.size = 1440 → Mem.Wf m → mword m 64 = Nat.toB256 1440 →
      Keeps M m 1248 → G ≤ g+200 →
      Reaches prog s (St b S m g) (tailAt 216 t_035a_c13) P) :
    Reaches prog s (St b S M G) (tailAt 172 t_035a_c13) P := by
  have push := fork.rules_push0
  fpay 200
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 1280 fee 3
  fwalk 3
  fwrite 1248 memsz 1280 fee 3
  fwalk 5
  fwrite 1280 memsz 1280 fee 6
  fwalk 5
  fwrite 1312 memsz 1312 fee 6
  fwalk 5
  fwrite 1344 memsz 1344 fee 6
  fwalk 5
  fwrite 1376 memsz 1376 fee 6
  fwalk 6
  fwrite 1408 memsz 1408 fee 6
  fwalk 1
  onorm
  refine rest _ _ ?_ (by mem_disch) ?_ ?_ (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp
  intro i l u
  unfold mword
  mem_simp

theorem build_key (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1280) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1248)
    (plan : Plan M id pk) (room : S.length ≤ 20) (gas : 500 ≤ G)
    (rest : ∀ (m : Mem) g, m.size = 1632 → Mem.Wf m → mword m 64 = Nat.toB256 1632 →
      Edit.MemoryKey m 1440 (initialFields id pk) → G ≤ g+500 →
      Reaches prog s (St b (Nat.toB256 1440 :: S) m g) t_04d0_c16 P) :
    Reaches prog s (St b (Nat.toB256 832 :: Nat.toB256 1232 :: S) M G)
      (tailAt 172 t_035a_c13) P := by
  have push := fork.rules_push0
  refine reserve fork size wf fp (by wroom) (by omega) ?_
  intro m g sz wm fm keep cost
  have prof := (keep 896 (by decide) (by decide)).trans plan.profile
  have mat := (keep 928 (by decide) (by decide)).trans plan.material
  clear plan fp wf size
  fpay 300
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz (by decide) (by decide) fm (by wroom)
  fwalk 4
  fwrite 64 memsz 1440 fee 3
  fwalk 3
  fread 896 memsz 1440
  fwalk 1
  fwrite 1440 memsz 1440 fee 7
  fwalk 4
  fread 928 memsz 1472
  fwalk 3
  fwrite 1472 memsz 1472 fee 6
  fwalk 6
  fwrite 1504 memsz 1504 fee 6
  fwalk 5
  fwrite 1536 memsz 1536 fee 6
  fwalk 3
  fwrite 1568 memsz 1568 fee 6
  fwalk 4
  fwrite 1600 memsz 1600 fee 7
  fwalk 1
  fby rx_jump (fs := prog) (j := 16) (g := t_04d0_c16) rfl
  unfold mword at prof mat
  onorm
  simp (disch := mem_disch) only [read_write_disj,prof,mat,List.set]
  refine rest _ _ ?_ (by mem_disch) ?_ ⟨?_,?_,?_,?_,?_,?_⟩ (by omega)
  · simp only [Mem.size_write_word_at,sz]; decide
  · unfold mword; mem_simp
  all_goals simp only [mword,initialFields,Nat.reduceAdd,Nat.reduceEqDiff,↓reduceIte]; mem_simp

end Blanc.Lift.Init.Member
