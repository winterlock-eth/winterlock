import FlatV.LiveAnswer
import FlatV.LiveEnd

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u v : Devm} {z slot : Nat}

theorem Preserves.before (p : Preserves u v) (st : u.state = b.state) : Preserves b v := by
  have eq : u.getCode = b.getCode := by
    funext a
    unfold Devm.getCode Devm.getAcct
    rw [st]
  refine ⟨?_,?_⟩
  · intro a
    rw [p.stor]
    unfold Devm.getStor Devm.getAcct
    rw [st]
  · intro a h
    rw [← eq] at h ⊢
    exact p.code a h

theorem Preserves.words_eq (pr : Preserves b u) (s : Sevm) : words s u = words s b :=
  funext (sto_of_stor pr.stor s.currentTarget)

theorem checkedCode (pr : Preserves b u) {a : Adr} {hash : B256}
    (ok : CodeMatches b a hash) : u.getCode a = b.getCode a := by
  refine pr.code a ?_
  intro empty
  apply ok.1
  rw [ByteArray.size_eq_length_toList,empty]
  rfl

/-- Code preservation is needed only for a nonempty adapter and, when
the profile names one, its nonempty dependency. -/
theorem Enabled.preserved {id : Nat} (ok : Enabled s b id) (pr : Preserves b u) :
    Enabled s u id := by
  have gate : Gate s u id := by
    refine ⟨?_,?_⟩
    · rw [sto_of_stor pr.stor,sto_of_stor pr.stor]
      exact ok.gate.admitted
    · rw [sto_of_stor pr.stor]
      exact ok.gate.unretired
  have profile : evmProfile s u id = evmProfile s b id := by
    unfold evmProfile
    rw [pr.words_eq]
  have adapter := checkedCode pr ok.checked.1
  refine ⟨gate,?_,?_,?_⟩
  · rw [profile]
    refine ⟨?_,?_⟩
    · unfold CodeMatches
      rw [adapter]
      exact ok.checked.1
    rcases ok.checked.2 with absent | ⟨nz,present⟩
    · exact .inl absent
    refine .inr ⟨nz,?_⟩
    unfold CodeMatches
    rw [checkedCode pr present]
    exact present
  · rw [profile,adapter]
    exact ok.adapter
  · rw [profile]
    intro nz
    rcases ok.checked.2 with absent | ⟨_,present⟩
    · exact (nz absent.1).elim
    rw [checkedCode pr present]
    exact ok.dependency nz

theorem CanManage.preserved (mgr : CanManage s b z) (pr : Preserves b u) :
    CanManage s u z := by
  have row : stored s u z = stored s b z := by unfold stored; rw [pr.words_eq]
  refine ⟨mgr.width,?_,?_,?_,?_⟩
  · rw [row,pr.words_eq]; exact mgr.era
  · rw [row,pr.words_eq]; exact mgr.epoch
  · rw [row]; exact mgr.bit
  · rw [row]; exact mgr.enabled.preserved pr

theorem ManagerReads.preserved {safe : Nat → Prop} (sep : ManagerReads s b z safe) (pr : Preserves b u) :
    ManagerReads s u z safe := by
  have row : stored s u z = stored s b z := by unfold stored; rw [pr.words_eq]
  refine ⟨sep.era,sep.row,?_,?_,?_,?_⟩
  · rw [pr.words_eq]; exact sep.head
  · rw [row]; exact sep.admission
  · rw [row]; exact sep.tombstone
  · rw [row]; exact sep.profile

variable {δ a f n G group : Nat} {M : Mem} {S : List B256}

/-- Commit after the verifier has answered, using the pre-call storage
and code observations for the survivor and the nonwrapping epoch. -/
theorem commit_after {l ptr z t : B256} (pr : Preserves b u)
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (size : 96 ≤ M.size) (near : f ≤ M.size+32)
    (high : f+1152 ≤ 65536) (al : M.size%32=0) (fits : M.size < 2^256) (af : (f+δ)%32=0) (small : δ<32)
    (stack : S.length ≤ 10) (gas : 160000 ≤ G) (hg : group < 2^64)
    (nonwrap : epochOf s b (headSlot (sto b s.currentTarget 0 % 2^64) group) + 1 < 2^64)
    (mgr : CanManage s b a)
    (sep : Untouched s b a (headSlot (sto b s.currentTarget 0 % 2^64) group)) :
    ∃ (v : Devm) (m : Mem) (g : Nat), G ≤ g+160000 ∧
      SFunc.RunExact prog s (St u (Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S)
        M G) t_1125_c57 (.returned (St v S m g)) := by
  refine commit_survives fork write room size near high al fits af small stack gas hg
    ?_ (mgr.preserved pr) ?_
  · unfold epochOf
    simp only [sto_of_stor pr.stor]
    exact nonwrap
  · rw [sto_of_stor pr.stor]
    exact sep.preserved pr

end Blanc.Lift.FlatSafeOwner.Live
