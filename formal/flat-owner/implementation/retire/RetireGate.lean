import FlatV.BoolReturn
import FlatV.ProfileMemory
import OwnerEvm.ReturnWord

/-! `active(id)`: `_admitted(id) && !status[id].retired && _present(id, _profile(id))`,
with its exact answer, the state it keeps and the memory it may allocate. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Admission and the retirement flag, read from storage only. The genesis
profile is admitted in era 1 without a stored word (`admittedFlag`, RowEra). -/
structure Gate (s : Sevm) (b : Devm) (id : Nat) : Prop where
  admitted : admittedFlag (sto b s.currentTarget) id
  unretired : sto b s.currentTarget (mapSlot id 5) / 2^64 % 256 = 0

/-- `_present(id, _profile(id))` on the account state: a built-in profile's
pinned verifier has its pinned code hash; any other profile passes
`Profiles.present` (plain adapter and dependency code of their pinned hashes). -/
def Observed (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  PresentFor b id (profileWord (sto b s.currentTarget) id)

def Active (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  Gate s b id ∧ Observed s b id

instance (s : Sevm) (b : Devm) (id : Nat) : Decidable (Gate s b id) :=
  decidable_of_iff (admittedFlag (sto b s.currentTarget) id ∧
    sto b s.currentTarget (mapSlot id 5) / 2^64 % 256 = 0)
    ⟨fun ⟨a,u⟩ => ⟨a,u⟩, fun ⟨a,u⟩ => ⟨a,u⟩⟩

instance (s : Sevm) (b : Devm) (id : Nat) : Decidable (Observed s b id) := by
  unfold Observed; infer_instance

instance (s : Sevm) (b : Devm) (id : Nat) : Decidable (Active s b id) := by
  unfold Active; infer_instance

theorem gate_iff (s : Sevm) (b : Devm) (id : Nat) : Gate s b id ↔
    (admittedFlag (sto b s.currentTarget) id ∧ sto b s.currentTarget (mapSlot id 5) / 2^64 % 256 = 0) :=
  ⟨fun ⟨x,y⟩ => ⟨x,y⟩, fun ⟨x,y⟩ => ⟨x,y⟩⟩

theorem Gate.storage {a : Devm} (h : a.getStor = b.getStor) (id : Nat) : Gate s a id ↔ Gate s b id := by
  have e : sto a = sto b := funext fun x => funext (sto_of_stor (congrFun h) x)
  rw [gate_iff, gate_iff, e]

theorem Gate.state {a : Devm} (h : a.state = b.state) (id : Nat) : Gate s a id ↔ Gate s b id :=
  Gate.storage (fromState h) id

theorem Observed.state {a : Devm} (h : a.state = b.state) (id : Nat) :
    Observed s a id ↔ Observed s b id := by
  unfold Observed
  rw [sto_state h]
  exact PresentFor.state h id _

theorem Active.state {a : Devm} (h : a.state = b.state) (id : Nat) : Active s a id ↔ Active s b id := by
  unfold Active
  rw [Gate.state h, Observed.state h]

/-- Bytes `active` may allocate: `_profile` of a built-in profile (`profileSpace`). -/
def activeSpace : Nat := 768

theorem activeRun {id f n : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (room : Room M f (768+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1010_c83 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧
      d = St a (Nat.toB256 (if Active s b id then 1 else 0) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 768 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  have wf := room.wf
  have room0 : Room M f n := ⟨room.wf, room.free, room.low, by have := room.high; omega⟩
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 164) (by decide) rfl p
  obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := admittedRun fork hid wf e
  clear e
  ow at p
  obrto p with h1
  · ow at p
    onorm at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch, sto_state sa1] at p
    ow at p
    simp only [mask8] at p
    onorm at h1
    have sc2 := sc1.trans (scratch_hash sc1.wf (Nat.toB256 id) (Nat.toB256 5))
    have st1 : sto (afterSload s a1 (Nat.toB256 (mapSlot id 5))) = sto b :=
      sto_state ((loadState _ _ _).trans sa1)
    have ret := sto_lt b s.currentTarget (mapSlot id 5)
    obrto p with h2
    · ow at p
      onorm at h2
      obtain ⟨_,_,e,p⟩ := enter (k := 130) (by decide) rfl p
      obtain ⟨a3,m3,g3,sa3,r3,k3,at3,rfl⟩ := profileRun fork hid (sc2.room room) e
      clear e
      ow at p
      obtain ⟨_,_,e,p⟩ := enter (k := 131) (by decide) rfl p
      obtain ⟨a4,m4,g4,sa4,sc4,rfl⟩ := presentIdRun fork hid r3.wf at3 e
      clear e
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      rw [st1]
      have gate : Gate s b id := ⟨h1, by simp only [Nat.reducePow] at h2 ret ⊢; omega⟩
      have sp := profileSpace_le id
      refine ⟨_,_,gas,f + profileSpace id,sa4.trans (sa3.trans ((loadState _ _ _).trans sa1)),
        St.congrStack ?_,sc4.room r3,by omega,by omega,?_⟩
      · simp only [List.set]
        congr 2
        apply flag_iff
        rw [PresentFor.state (sa3.trans ((loadState _ _ _).trans sa1))]
        exact ⟨fun h => ⟨gate,h⟩, fun h => h.2⟩
      · exact (sc2.keeps.thenKeep k3 (le_refl f)).thenKeep sc4.keeps (le_refl f)
    · ow at p
      onorm at h2
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      have na : ¬Active s b id := by
        intro h
        have u := h.1.unretired
        simp only [Nat.reducePow] at h2 u ret
        omega
      refine ⟨_,_,gas,f,(loadState _ _ _).trans sa1,St.congrStack ?_,sc2.room room0,le_refl f,by omega,
        sc2.keeps⟩
      simp only [List.set, na, ↓reduceIte]
      split
      · rename_i hb
        simp only [Nat.reducePow] at h2 hb ret
        omega
      · rfl
  · ow at p
    onorm at h1 p
    obrto p with h2
    · onorm at h2
      exact absurd h2 h1
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have na : ¬Active s b id := fun h => h1 h.1.admitted
    refine ⟨_,_,gas,f,sa1,St.congrStack ?_,sc1.room room0,le_refl f,by omega,sc1.keeps⟩
    simp only [List.set, na, h1, ↓reduceIte]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.activeRun
#print axioms Blanc.Lift.FlatSafeOwner.Active.state
