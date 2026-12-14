import FlatV.RetireGate
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The row helper used by this call, including its returned pointer. -/
def RowRead (s : Sevm) (b : Devm) (row ptr : B256) : Prop :=
  ∃ pre m g t tail, SFunc.Run prog s (St pre (row :: t :: tail) m g) t_0831_c74 (.returned b) ∧
    b.stack = ptr :: tail

def keyPtr (b : Devm) (ptr : B256) := b.memory.read ptr.toNat 32
def rightsAt (b : Devm) (ptr : B256) :=
  (keyPtr b ptr).2.read ((keyPtr b ptr).1.toB256 + Nat.toB256 160).toNat 32
def idAt (b : Devm) (ptr : B256) :=
  ((rightsAt b ptr).2.read (keyPtr b ptr).1.toB256.toNat 32).1.toB256

def Manager (s : Sevm) (b : Devm) (row : B256) : Prop :=
  ∃ after ptr, after.getStor = b.getStor ∧ RowRead s after row ptr ∧
    Nat.toB256 1 &&& (rightsAt after ptr).1.toB256 ≠ 0 ∧ Active s after (idAt after ptr).toNat

private theorem active_word {id : B256} (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (id :: tag :: S) M G) t_0fde_c54 (.returned d))
    (ok : Good d) : Active s b id.toNat := by
  exact active_gate (id := id.toNat) fork (by rw [toB256_toNat]; exact run : SFunc.Run prog s
    (St b (Nat.toB256 id.toNat :: tag :: S) M G) t_0fde_c54 (.returned d)) ok

theorem manager_check {row : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (row :: tag :: S) M G) t_12c6_c89 (.returned d)) : Manager s b row := by
  have p := run.cut
  ow at p
  obtain ⟨after,Y,_,hs,len,⟨gas,rows⟩,st,p⟩ := capture (k := 74) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨ptr,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obrto p with right
  · ow at p
    obtain ⟨a,Y,_,_,len,⟨g,active⟩,ha,p⟩ := capture (k := 54) fork (by decide) rfl rfl
      (by exact .cons trivial (.cons rfl .nil)) p
    change Y.length = 1 at len
    obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp len
    ow at p
    obr p with ok
    refine ⟨after,ptr,hs,⟨_,_,_,_,_,rows,st⟩,eqCheck_eq_zero right,?_⟩
    exact active_word fork active ⟨flag,_,ha,eqCheck_eq_zero (eqCheck_ne_zero ok)⟩
  · ow at p
    obr p with bad
    exact (right (eqCheck_ne_zero bad)).elim

theorem Manager.transport {row : B256} (h : Manager s b row) (eq : d.getStor = b.getStor) :
    Manager s d row := by
  obtain ⟨after,p,st,r⟩ := h
  exact ⟨after,p,st.trans eq.symm,r⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.manager_check
