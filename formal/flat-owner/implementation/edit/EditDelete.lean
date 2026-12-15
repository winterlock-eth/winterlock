import FlatV.EditDeleteGuard
import FlatV.EditClear
import FlatV.EditAdvance
import FlatV.EditCopy
import FlatV.EditSurvivor

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The compiled guard compares hashes. The row is cleared even without
a second-preimage assumption about the supplied bytes. -/
structure Removed (s : Sevm) (b d : Devm) : Prop where
  occupied : (lookup s b 36).stamp ≠ 0
  noProof : sliceLen s 292 = 0
  fits : Fits s 68
  hash : Hk (editKeyBytes s) = Hk (List.replicate 192 0)
  change : ∃ c, Advanced s (sto b s.currentTarget) (sto c s.currentTarget) ∧ Cleared s c d

theorem Cleared.transport {post : Devm} (h : Cleared s b d) (same : post.getStor = d.getStor) :
    Cleared s b post := by
  have eq : sto post s.currentTarget = sto d s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  constructor <;> rw [eq]
  · exact h.blank
  · exact h.date
  · exact h.other
  · exact h.optionsPadding
  · exact h.tagPadding

theorem Removed.transport {post : Devm} (h : Removed s b d) (same : post.getStor = d.getStor) :
    Removed s b post := by
  obtain ⟨occ,proof,fits,hash,c,head,clear⟩ := h
  exact ⟨occ,proof,fits,hash,c,head,clear.transport same⟩

theorem Removed.blank (h : Removed s b d) : lookup s d 36 = FlatSafeOwner.blank := by
  obtain ⟨_,_,clear⟩ := h.change
  unfold lookup lookupData
  rw [clear.blank]
  simp

theorem Removed.date (h : Removed s b d) : sto d s.currentTarget (mapSlot (cdw s 36) 7) = 0 := by
  obtain ⟨_,_,clear⟩ := h.change
  exact clear.date

theorem Removed.head (h : Removed s b d) (sep : Separated s b) : HeadEffect s b d := by
  obtain ⟨_,adv,clear⟩ := h.change
  exact headEffect adv clear.other sep

def deleteSpace := 640 + (192 + (576 + managerSpace))

theorem remove {issuer a b1 c : B256} (fork : CoveredFork s.benvStat.fork)
    (ht : cdw s 36 < 2^128) (hsur : cdw s 324 < 2^128)
    (init : b.getStor = initial.getStor) (space : Space M deleteSpace)
    (p : SFunc.RunCut prog s [] (St b ((Nat.toB256 (lookup s initial 36).stamp =? 0) ::
      issuer :: Nat.toB256 (cdw s 324) :: sliceLen s 292 :: a :: b1 :: c :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0de8_c65 (.done (.returned d))) :
    Removed s initial d ∧ Manager s d (Nat.toB256 (cdw s 324)) ∧
      d.logs = b.logs ++ [deletedLog s] := by
  obtain ⟨_,room⟩ := space
  obtain ⟨empty,proof,hash,base,_,_,same,guardLogs,⟨ptr,room⟩,p⟩ :=
    delete_guard (n := 192+(576+managerSpace)) fork room p
  have occupied : (lookup s initial 36).stamp ≠ 0 := by
    intro h
    rw [h] at empty
    exact eqCheck_eq_zero empty rfl
  ow at p
  onorm at p
  obtain ⟨_,_,a1,p⟩ := call (k := 97) (by decide) rfl p
  obtain ⟨_,_,rfl,size,key⟩ := copy (n := 576+managerSpace) room.free a1
  obtain ⟨fields,free,_⟩ := key room
  ow at p
  obtain ⟨_,after,a2,p⟩ := call (k := 98) (by decide) rfl p
  obtain ⟨left,_,stack,adv,_⟩ := advance (n := managerSpace) fork free ht room.low le_rfl fields size a2
  rw [St.self stack rfl] at p
  obtain ⟨post,_,_,_,cleared,logs,space,p⟩ := clear fork ht left p
  obtain ⟨final,finalLogs,manager⟩ := finishManager fork hsur space p
  have eq : sto base s.currentTarget = sto initial s.currentTarget :=
    funext (sto_of_stor (congrFun (same.trans init)) s.currentTarget)
  rw [eq] at adv
  have headLogs := silentCall (k := 98) (by decide) rfl a2
  refine ⟨⟨occupied,proof,size,hash,after,adv,cleared.transport final⟩,manager,?_⟩
  rw [finalLogs,logs,headLogs,guardLogs]

end Blanc.Lift.FlatSafeOwner.Edit
