import FlatV.EditFields
import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MemoryKey RowPrefix put put_lt insert)
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {ptr k G : Nat} {S : List B256}

/-- The constructor emits shifts and subtractions for the two wider
masks. The four bit insertions use the runtime proof of Edit.insert. -/
def keyWrites := tailAt 92 t_05da_c19
def scopeWrite := tailAt 108 t_05da_c19
def startWrite := tailAt 142 t_05da_c19
def heightWrite := tailAt 176 t_05da_c19
def rightsWrite := tailAt 202 t_05da_c19
def metadata := tailAt 228 t_05da_c19

def Step (src dst : SFunc) (offset i n : Nat) : Prop :=
  ∀ {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {ptr k G : Nat} {S : List B256},
    ShanghaiOnwards s.benvStat.fork → ptr+192 < 2^256 → MemoryKey M ptr fields →
    mword M (ptr+offset) = Nat.toB256 (fields offset) →
    fields offset < 2^n → RowPrefix s b k fields →
    SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: S) M G) src (.done (.returned d)) →
    ∃ c m gas, RowPrefix s c k fields ∧ c.logs = b.logs ∧
      sto c s.currentTarget (k+2) = put i n (sto b s.currentTarget (k+2)) (fields offset) ∧
      MemoryKey m ptr fields ∧ m.data = M.data ∧ (Mem.Wf M → Mem.Wf m) ∧
      (∀ j, j%2^256 ≠ (k+2)%2^256 → sto c s.currentTarget j = sto b s.currentTarget j) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 k :: Nat.toB256 ptr :: S) m gas) dst (.done (.returned d))

private theorem update {i n v : Nat} (pre : RowPrefix s b k fields) (hv : v < 2^n) (h : i+n ≤ 256) :
    let c := afterSstore s (afterSload s b (Nat.toB256 (2+k))) (Nat.toB256 (2+k))
      (Nat.toB256 (put i n (sto b s.currentTarget (2+k)) v))
    RowPrefix s c k fields ∧ sto c s.currentTarget (k+2) = put i n (sto b s.currentTarget (k+2)) v := by
  dsimp only
  have ne : k % 2^256 ≠ (k+2) % 2^256 := by omega
  have other : (k+1) % 2^256 ≠ (k+2) % 2^256 := by omega
  simp only [RowPrefix,Nat.add_comm 2 k,sto_afterSstore,sto_afterSload,
    ite_eq_right ne,ite_eq_right other,↓reduceIte,Nat.mod_eq_of_lt (put_lt (sto_lt ..) hv h)]
  exact ⟨pre,trivial⟩

private theorem other {v : Nat} :
    let c := afterSstore s (afterSload s b (Nat.toB256 (2+k))) (Nat.toB256 (2+k)) (Nat.toB256 v)
    ∀ j, j%2^256 ≠ (k+2)%2^256 → sto c s.currentTarget j = sto b s.currentTarget j := by
  intro c j ne
  unfold c
  rw [Nat.add_comm 2 k,sto_afterSstore,ite_eq_right ne,sto_afterSload]

private theorem readKey (key : MemoryKey M ptr fields) (pos : Nat) :
    MemoryKey (M.read pos 32).2 ptr fields :=
  ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩

theorem constructorMask64 :
    Nat.toB256 115792089237316195423570985008687907853269984665640564039476030751986839191551 =
      Nat.toB256 18446744073709551615 := by decide +kernel

private theorem constructorMask160 :
    Nat.toB256 115792089237316195423570985010149409490600887583844248872173867027569062182911 =
      Nat.toB256 1461501637330902918203684832716283019655932542975 := by decide +kernel

local macro "storeField " steps:num i:num n:num m:num shift:num : tactic =>
  `(tactic| (
    intro s b d M fields ptr k G S fork bound key value fits pre path
    walk $steps at path
    onorm at path
    first | rw [constructorMask64] at path | rw [constructorMask160] at path | skip
    unfold mword at value
    rw [value] at path
    rw [insert (m := $m) (shift := $shift) (i := $i) (n := $n) (sto_lt ..) fits
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at path
    have changed := update (i := $i) pre fits (by decide)
    exact ⟨_,_,_,changed.1,by rw [afterSstore_logs,afterSload_logs],changed.2,readKey key _,rfl,by intro wf; mem_disch,other,path⟩))

theorem scope_step : Step scopeWrite startWrite 64 0 160 := by storeField 34 0 160 1461501637330902918203684832716283019655932542975 0
theorem start_step : Step startWrite heightWrite 96 160 64 := by storeField 34 160 64 18446744073709551615 20
theorem height_step : Step heightWrite rightsWrite 128 224 8 := by storeField 26 224 8 255 28
theorem rights_step : Step rightsWrite metadata 160 232 8 := by storeField 26 232 8 255 29

end Blanc.Lift.Init.Member
