import FlatV.EditDefs

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd ρ : B256} {f g : SFunc} {r : Seg} {e : Entry}

abbrev internal (k : Nat) := Routes.safe (.callNext k .ret) = true
abbrev readOnly (k : Nat) := (Routes.summary k).all (fun t => decide (Routes.Event.write ∉ t)) = true

theorem call (ok : internal k) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  exact (Routes.noEarlyExit (f := .ret) ok lookup h).elim

theorem unchanged {d : Devm} (fork : CoveredFork s.benvStat.fork)
    (ro : readOnly k) (hg : prog[k]? = some g) (h : SFunc.Run prog s b g (.returned d)) :
    d.getStor = b.getStor := by
  obtain ⟨t,mem,path⟩ := Routes.trace fork (Routes.entry hg).1 h
  exact path.readOnly (of_decide_eq_true (List.all_eq_true.mp ro t ((Routes.entry hg).2 t mem)))

theorem skip (fork : CoveredFork s.benvStat.fork) (ok : internal k) (ro : readOnly k)
    (he : cert.entries[k]? = some e) (hg : prog[k]? = some g)
    (frame : FrameMatches ρ e.frame (S.take e.frame.length))
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ d Y G', d.getStor = b.getStor ∧ Y.length = e.rets ∧
        (∃ gas, SFunc.Run prog s (St b S M gas) g (.returned d)) ∧
        SFunc.RunCut prog s [] (St d (Y ++ S.drop e.frame.length) d.memory G') f r := by
  obtain ⟨_, d, h, c⟩ := call ok hg run
  obtain ⟨Y, hY, len⟩ := h.entry_stack_below id cert_check fork he hg
      (List.take_append_drop _ _).symm frame
  rw [St.stack] at hY
  refine ⟨d,Y,d.gasLeft,unchanged (b := St b S M _) fork ro hg h,len,⟨_,h⟩,?_⟩
  rwa [← St.self hY rfl]

end Blanc.Lift.FlatSafeOwner.Edit
