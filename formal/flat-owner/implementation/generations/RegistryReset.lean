import FlatV.RegistryState

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}

/-- The constructor established the descriptor of its sole admitted profile.
Every other observed admission word was left empty. -/
theorem Init.registered_at {p : Profile} {pk : Nat}
    (raw : Init.Writes s d p pk) (dis : Init.Distinct s p pk) (reusable : p.oneTime = false)
    (frame : Init.Frame s p pk r v) (stored : evmProfile s d (profileHash p) = p) :
    Registered s d (Agile.ident v) := by
  intro admitted
  have eq := (Init.bootstrap_reads raw dis reusable frame).admittedAt
  change words s d (mapSlot (Agile.ident v) 5) = _ at eq
  by_cases same : Agile.ident v = profileHash p
  · rw [same,stored]
  rw [eq,ite_eq_right same,Nat.zero_mod] at admitted
  contradiction

namespace Reset

/-- The only admission rewritten during reset belongs to the heir. Its
acceptance signature passed the admission check before the era advanced. -/
theorem registered {m : Agile.State} {e : Agile.Env} {reads : Agile.Row → Scheme → Prop}
    (image : s.code = code) (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (ctx : Context s b c m e reads) (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Untouched s)) (nz : era.read (words s b) ≠ 0) :
    Registered s d (Agile.ident v) := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have post := effect auth applied ctx.sep ctx.blank
  by_cases same : Agile.ident v = cdw s 100
  · intro _
    rw [profile_eq away post.other]
    apply pre
    have old : words s b (mapSlot (cdw s 100) 5) % 2^64 = words s b 0 % 2^64 :=
      auth.acceptance.1.admitted
    rw [same,old]
    change words s b 0 / 1 % 2^64 ≠ 0 at nz
    rwa [Nat.div_one] at nz
  have adm := (ctx.frames r v read).admission same
  rw [ctx.hash] at adm
  exact pre.keep away adm post.other

end Reset
end Blanc.Lift.FlatSafeOwner
