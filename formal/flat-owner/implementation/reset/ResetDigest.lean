import FlatV.ResetDigestEncoding
import FlatV.ResetDigestDomain
import FlatV.ResetDigestHead

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {free G u : Nat} {tag : B256} {S : List B256}

/-- Reset authorizations use operation four or five and bind the signer's
current group head, issuer stamp, member domain and all four plan fields. -/
def resetHash (s : Sevm) (w : Nat → Nat) (role : Nat) :=
  let k := resetHeadSlot s w
  signedHash s w (4+role)
    (resetBody s (w k) (w (k+1) % 2^64) (w (k+1) / 2^64 % 2^64))

private theorem digest_path {role : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (room : Room M free (2048+u))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (4+role) :: Nat.toB256 1964 :: Nat.toB256 0 ::
      Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0d1c_c13 (.done (.returned d))) :
    d.stack = Nat.toB256 (resetHash s (sto b s.currentTarget) role) :: S ∧
      (∃ next, Room d.memory next u ∧ free ≤ next) ∧ Keeps M d.memory free ∧
      cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨_,_,_,_,same,r,first,mem,ep,wr,a,p⟩ :=
    digest_head (f := free) (n := 256+(160+(3*320+(192+u)))) fork hs ⟨wf,fp,lo,by omega⟩ p
  obtain ⟨_,_,rfl,r,second,body,era,who⟩ := digestEncoding mem ep wr
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) r a
  obtain ⟨st,⟨g,space,le⟩,third⟩ := finish_body fork hs r p
  rw [same,body] at st
  exact ⟨st,⟨g,space,by omega⟩,first.thenKeep (second.thenKeep third le_rfl) (by omega),era,who⟩

theorem digest {role : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M free (2048+u))
    (hs : cdw s 4 < 2^128) (flag : role ≤ 1)
    (run : SFunc.Run prog s (St b (Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0d09_c63 (.returned d)) :
    d.stack = Nat.toB256 (resetHash s (sto b s.currentTarget) role) :: S ∧
      (∃ next, Room d.memory next u ∧ free ≤ next) ∧ Keeps M d.memory free ∧
      d.getStor = b.getStor ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  have same := Edit.unchanged (k := 63) fork (by decide) rfl run
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at zero p
    have eq : role = 0 := by omega
    subst role
    obtain ⟨st,space,keep,widths⟩ := digest_path (role := 0) fork hs room p
    exact ⟨st,space,keep,same,widths⟩
  walk 2 at p
  onorm at nonzero p
  have eq : role = 1 := by omega
  subst role
  obtain ⟨st,space,keep,widths⟩ := digest_path (role := 1) fork hs room p
  exact ⟨st,space,keep,same,widths⟩

end Blanc.Lift.FlatSafeOwner.Reset
