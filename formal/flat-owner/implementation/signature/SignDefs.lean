import FlatV.Select
import FlatV.RowMemory

/-! Envelope fields and the call helpers of the signature proofs. The ABI slice
words and the three call lemmas are the same as edit's (EditFront, EditCalls);
they live here so that the signature proofs need no edit module. -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3000000

/- Straight-line steps of a run, `n` at a time (edit's `walk`). -/
open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
elab "swalk " n:num " at " h:ident : tactic => do
  for _ in [:n.getNat] do
    unless ← OwnerEvm.Walk.stepTac h do throwError "expected another straight-line step"

/-- The dynamic `bytes` argument whose offset word is at calldata `field`. Offsets need not be
canonical. -/
def sliceWord (s : Sevm) (field : Nat) := 4 + cdw s field
def sliceLen (s : Sevm) (field : Nat) := Nat.toB256 (cdw s (sliceWord s field % 2^256))
def slicePtr (s : Sevm) (field : Nat) := Nat.toB256 (sliceWord s field + 32)

def pos (s : Sevm) := (slicePtr s 36).toNat
def size (s : Sevm) := (sliceLen s 36).toNat
def row (s : Sevm) := cdw s (pos s)
def kind (s : Sevm) := cdw s (pos s + 32)
def start (s : Sevm) := if kind s = 2 then 128 else 416
def proofPtr (s : Sevm) := pos s + start s
def proofLen (s : Sevm) := cdw s (pos s + (start s - 32))
def nonce (s : Sevm) := cdw s (pos s + 352)
def account (s : Sevm) := s.caller.toB256.toNat
def flag (s : Sevm) := Nat.toB256 (if kind s = 2 then 1 else 0)

variable {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd ρ : B256} {f g : SFunc} {r : Seg} {e : Entry}

/-- The tree after `n` straight-line steps. -/
def tailAt : Nat → SFunc → SFunc
  | 0, f => f
  | n+1, .next _ f | n+1, .dest f => tailAt n f
  | _, f => f

/-- Every account with code keeps it: what a static call leaves (`staticcall_code`). -/
def CodeKept (b u : Devm) : Prop := ∀ a, (b.getCode a).toList ≠ [] → u.getCode a = b.getCode a

theorem CodeKept.refl (b : Devm) : CodeKept b b := fun _ _ => rfl

theorem CodeKept.trans {b u v : Devm} (h : CodeKept b u) (k : CodeKept u v) : CodeKept b v := by
  intro a nonempty
  rw [k a (by rwa [h a nonempty]), h a nonempty]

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

end Blanc.Lift.FlatSafeOwner.Sign
