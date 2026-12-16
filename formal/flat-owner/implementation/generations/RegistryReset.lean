import FlatV.RegistryState
import FlatV.ResetBridge

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}

namespace Reset

/-- The only admission rewritten during reset belongs to the heir. Its
acceptance passed the admission gate before the era advanced: admitted in
the entry era, or the genesis built-in in era one. -/
theorem registered {u : Devm} {m : Agile.State} {e : Deadline.Env} {reads : Agile.Row → Scheme → Prop}
    (image : s.code = code) (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (ctx : Context s b u c m e reads) (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Untouched s)) :
    Registered s d (Agile.ident v) := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have post := effect auth applied ctx.sep ctx.blank
  by_cases same : Agile.ident v = cdw s 100
  · intro _
    rw [profile_eq away post.other]
    obtain ⟨x⟩ := acceptance auth
    obtain ⟨w⟩ := x.verified
    have hid : keyId x.memory x.ptr = cdw s 100 := by
      unfold keyId
      rw [x.root.id, toNat_toB256', Nat.mod_eq_of_lt (cdw_lt s 100)]
    have gate := (Gate.storage x.stor _).mp w.gate
    rw [hid] at gate
    rw [same] at pre ⊢
    rcases gate.admitted with era | ⟨_,genesis⟩
    · apply pre
      unfold words
      rw [era]
      exact Nat.ne_of_gt (eraWord_pos _).1
    · rw [genesis]
      unfold profileWord
      rw [ite_eq_left (by decide : builtinCode lsfId ≠ 0)]
      exact Config.builtin_hash _ (by decide)
  exact pre.keep away ((ctx.frames r v read).admission same) post.other

end Reset
end Blanc.Lift.FlatSafeOwner
