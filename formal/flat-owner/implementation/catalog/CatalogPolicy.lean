import FlatV.LivePreserve
import FlatV.ConfigBegin

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b u : Devm} {id : Nat}

/-- The enable path reads the submitted profile, even when it was
never registered. Retirement needs no code from the proposed profile. -/
structure Available (s : Sevm) (b : Devm) (id : Nat) : Prop where
  fresh : words s b (mapSlot id 5) % 2^64 ≠ words s b 0 % 2^64
  present : ProfileMatches b (Config.proposed s)
  adapter : (b.getCode (Nat.toB256 (Config.proposed s).adapter).toAdr).size < 2^256
  dep : Nat.toB256 (Config.proposed s).dependency ≠ 0 →
    (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).size < 2^256

theorem Available.preserved (ok : Available s b id) (pr : Preserves b u) :
    Available s u id := by
  have adapter := checkedCode pr ok.present.1
  refine ⟨by rw [pr.words_eq]; exact ok.fresh,⟨?_,?_⟩,by rw [adapter];exact ok.adapter,?_⟩
  · unfold CodeMatches
    rw [adapter]
    exact ok.present.1
  · rcases ok.present.2 with absent | ⟨nz,present⟩
    · exact .inl absent
    refine .inr ⟨nz,?_⟩
    unfold CodeMatches
    rw [checkedCode pr present]
    exact present
  · intro nz
    rcases ok.present.2 with absent | ⟨_,present⟩
    · exact (nz absent.1).elim
    rw [checkedCode pr present]
    exact ok.dep nz

def Outside (s : Sevm) (id j : Nat) :=
  if cdw s 228 = 0 then j % 2^256 ≠ mapSlot id 6 % 2^256
  else j % 2^256 ≠ mapSlot id 5 % 2^256 ∧
    ∀ i, i < 6 → j % 2^256 ≠ (mapSlot id 4+i) % 2^256

structure Change (s : Sevm) (b : Devm) (id : Nat) : Prop where
  write : s.isStatic = false
  lower : 228 ≤ s.data.length
  limit : s.data.length < 2^64
  adapter : cdw s 36 < 2^160
  dep : cdw s 100 < 2^160
  bit : cdw s 196 ≤ 1
  enable : cdw s 228 ≠ 0 → Available s b id
  manager : CanManage s b (cdw s 292)
  sep : ManagerReads s b (cdw s 292) (Outside s id)

theorem Change.preserved (ok : Change s b id) (pr : Preserves b u) :
    Change s u id :=
  ⟨ok.write,ok.lower,ok.limit,ok.adapter,ok.dep,ok.bit,
    fun nonzero => (ok.enable nonzero).preserved pr,ok.manager.preserved pr,ok.sep.preserved pr⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
