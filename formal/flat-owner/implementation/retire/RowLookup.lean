import FlatV.RowLoad

/-! Either freshness mismatch returns a blank row. Scratch writes during the epoch check leave the returned fields intact. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def RowResult (b d : Devm) (S : List B256) (n : Nat) (r : RowData) :=
  d.getStor = b.getStor ∧ ∃ f, d.stack = Nat.toB256 f :: S ∧ RowFrame d.memory f n r

theorem RowResult.transport {a : Devm} {r : RowData} {n : Nat}
    (h : RowResult b d S n r) (same : b.getStor = a.getStor) : RowResult a d S n r :=
  ⟨h.1.trans same,h.2⟩

theorem chooseRow {f n : Nat} {r : RowData} {flag z dst : B256}
    (frame : RowFrame M f (320+n) r)
    (p : SFunc.RunCut prog s [] (St b (dst :: flag :: Nat.toB256 f :: z :: tag :: S) M G)
      (.branchTo t_09da_c7 8) (.done (.returned d))) :
    RowResult b d S n (if flag = 0 then blank else r) := by
  obrto p with h
  · rw [ite_eq_left h]
    obtain ⟨_,rfl⟩ := clearRow frame.room p
    refine ⟨rfl,f+320,rfl,?_⟩
    rw [St.memory]
    exact row_frame frame.room blank
  rw [ite_eq_right h]
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have high := frame.room.high
  have room : Room M (f+320) n := {frame.room with high := by omega}
  refine ⟨rfl,f,rfl,?_⟩
  rw [St.memory]
  exact {frame with room := room}

def rowHead (w : Nat → Nat) (z : Nat) :=
  w (headSlot (w 0 % 2^64) (z / 2^64) + 1) % 2^64

theorem compareEpoch {f n z : Nat} {r : RowData} {test : B256}
    (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128)
    (bound : r.epoch < 2^64) (frame : RowFrame M f (320+n) r)
    (p : SFunc.RunCut prog s [] (St b (test :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) M G)
      t_099a_c74 (.done (.returned d))) :
    RowResult b d S n (if rowHead (sto b s.currentTarget) z = r.epoch then r else blank) := by
  have hS := fork.shanghaiOnwards
  have hi := frame.room.high
  have hf := frame.lo
  have wf := frame.room.wf
  have epoch := frame.epoch
  unfold mword at epoch
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch, mask64] at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,epoch] at p
  onorm at p
  have small : r.epoch % 2^256 = r.epoch := Nat.mod_eq_of_lt (by omega)
  have short : r.epoch % 2^64 = r.epoch := Nat.mod_eq_of_lt bound
  simp only [Nat.reducePow] at small short
  simp only [mask64, small, Nat.reducePow,short,Nat.add_comm 1] at p
  have h := chooseRow (frame.scratch (by mem_disch) (by
    intro i hi
    unfold mword
    mem_simp)) p
  unfold rowHead headSlot
  simp only [Nat.reducePow]
  onorm at h
  have ans := h.transport (a := b) (by funext a; simp only [afterSload_getStor])
  simpa only [ite_not] using ans

/-- A stale tag deletes the entire memory result, including the stamp. -/
def lookupData (w : Nat → Nat) (z : Nat) :=
  let r := rowData w (mapSlot z 3)
  if w 0 % 2^64 = r.era then
    if rowHead w z = r.epoch then r else blank
  else blank

theorem rowLookup {z f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+(320+(320+n)))) (hz : z < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74 (.returned d)) :
    RowResult b d S n (lookupData (sto b s.currentTarget) z) := by
  obtain ⟨_,_,a,p⟩ := rowBegin room hz run
  obtain ⟨u,_,_,same,frame,p⟩ := loadRow a fork p
  let k := mapSlot z 3
  let w := sto b s.currentTarget
  have eb : (rowData w k).epoch < 2^64 := Nat.mod_lt _ (by decide)
  unfold lookupData
  obrto p with h
  · have eq : w 0 % 2^64 = (rowData w k).era := by
      by_contra ne
      change changedEra w k = 0 at h
      rw [changedEra,ite_eq_left ne] at h
      exact absurd h (by decide)
    rw [ite_eq_left eq]
    have cmp := compareEpoch fork hz eb frame p
    have stor : sto u s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [stor] at cmp
    exact cmp.transport same
  have ne : ¬w 0 % 2^64 = (rowData w k).era := by
    intro eq
    apply h
    change changedEra w k = 0
    rw [changedEra,ite_eq_right (not_not.mpr eq)]
    rfl
  rw [ite_eq_right ne]
  ow at p
  have ans := chooseRow frame p
  have miss : (changedEra w k =? 0) = 0 := by
    show B256.eqCheck _ _ = _
    unfold B256.eqCheck
    rw [ite_eq_right h]
  rw [ite_eq_left miss] at ans
  exact ans.transport same

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.rowLookup
