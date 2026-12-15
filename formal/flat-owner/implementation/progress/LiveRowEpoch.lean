import FlatV.BuildAdvanceErase
import FlatV.RowLookup
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b before : Devm} {M : Mem} {G slot cap start f z : Nat}
    {tag test : B256} {S : List B256}

def RowOut (before : Devm) (start cap f : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ c m g, start ≤ g+30000 ∧ c.state = before.state ∧ m.size = cap ∧
    o = .returned (St c (Nat.toB256 f :: S) m g)

theorem row_state (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).state = b.state := by
  unfold afterSload
  split <;> rfl

macro "rowSize" : tactic => `(tactic| repeat' (first | assumption | apply Mem.size_write_word_of_le | omega))

macro "rowScratch " i:num " capAt " cap:term " alignAt " a:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $i) (n := $cap) (c := 3) rfl (by rowSize)
    (by rw [memExtSize_of_le $a (by omega),Nat.sub_self]) rfl)

theorem compare_until_return {e : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = cap) (align : cap%32 = 0) (lo : 128 ≤ f)
    (inside : f+320 ≤ cap) (high : f+320 ≤ 81920) (wf : Mem.Wf M)
    (atEpoch : mword M (f+96) = Nat.toB256 e) (hz : z < 2^128)
    (bound : e < 2^64) (fp : mword M 64 = Nat.toB256 (f+320)) (same : b.state = before.state)
    (len : S.length ≤ 40) (gas : 5000 ≤ G) (spent : start ≤ G+25000)
    (tail : ∀ (u : Devm) (m : Mem) (g : Nat) (dst flag : B256), u.state = before.state →
      m.size = cap → Room m (f+320) 0 → start ≤ g+29900 → 100 ≤ g →
      (rowHead (sto b s.currentTarget) z = e → flag ≠ 0) →
      Reaches prog s (St u (dst :: flag :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) m g)
        (.branchTo t_0a04_c8 9) P) :
    Reaches prog s (St b (test :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) M G)
      t_09c4_c75 P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 10
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 5
  rowScratch 0 capAt cap alignAt align
  fwalk 4
  rowScratch 32 capAt cap alignAt align
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := cap) (c := 42) rfl rfl
    (by rowSize) align (by omega) rfl rfl (by wroom)
  fwalk 6
  rowScratch 0 capAt cap alignAt align
  fwalk 2
  rowScratch 32 capAt cap alignAt align
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := cap) (c := 42) rfl rfl
    (by rowSize) align (by omega) rfl rfl (by wroom)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 3
  fby rx_mloadN (i' := f+96) (n := cap) (v := Nat.toB256 e)
    (by onorm) (by rowSize) align (by omega) (by mem_simp; exact atEpoch) (by wroom)
  fwalk 9
  have group : z / 2^64 % 2^64 = z / 2^64 := Nat.mod_eq_of_lt (by omega)
  have small : e % 2^256 = e := Nat.mod_eq_of_lt (by omega)
  have short : e % 2^64 = e := Nat.mod_eq_of_lt bound
  simp only [Nat.reducePow] at group small short
  onorm
  simp only [scratch,mask64,group,small,short,Nat.reducePow,Nat.add_comm 1]
  refine tail _ _ _ _ _ ?_ (by rowSize) ?_ (by omega) (by omega) ?_
  · simp only [row_state,same]
  · refine ⟨by mem_disch,?_,by omega,by omega⟩
    mem_simp
    exact fp
  · intro age
    unfold rowHead headSlot at age
    simp only [Nat.reducePow] at age
    rw [age]
    onorm
    decide

theorem row_compare {e : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = cap) (align : cap%32 = 0) (lo : 128 ≤ f)
    (inside : f+320 ≤ cap) (high : f+320 ≤ 81920) (wf : Mem.Wf M)
    (atEpoch : mword M (f+96) = Nat.toB256 e) (hz : z < 2^128)
    (age : rowHead (sto b s.currentTarget) z = e) (fp : mword M 64 = Nat.toB256 (f+320))
    (same : b.state = before.state)
    (len : S.length ≤ 40) (gas : 5000 ≤ G) (spent : start ≤ G+25000) :
    Reaches prog s (St b (test :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) M G)
      t_09c4_c75 (RowOut before start cap f S) := by
  refine compare_until_return (start := start) (before := before) fork size align lo inside high wf
    atEpoch hz (by rw [←age]; exact Nat.mod_lt _ (by decide)) fp same len gas spent ?_
  intro u m g dst flag st sz _ cost left passed
  fpay 80
  fby rx_branchTo_succ (j := 9) (passed age) rfl
  fwalk 4
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,?_,st,sz,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live
