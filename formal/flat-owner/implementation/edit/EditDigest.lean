import FlatV.EditDigestEncoding
import FlatV.EditDomain
import FlatV.EditDigestHead

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- Role 0 requests an edit proof (op 1), role 1 a possession proof (op 2). -/
def editHash (s : Sevm) (w : Nat → Nat) (role : Nat) :=
  let k := editHeadSlot s w
  signedHash s w (role+1)
    (editBody s (w k) (w (k+1) % 2^64) (w (k+1) / 2^64 % 2^64))

private theorem digest_path {role : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (room : Room M f (192+(352+(160+(3*320+(192+n))))))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (role+1) :: Nat.toB256 5018 :: Nat.toB256 0 :: Nat.toB256 role ::
      Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_12fc_c19 (.done (.returned d))) :
    d.stack = Nat.toB256 (editHash s (sto b s.currentTarget) role) :: S ∧ (∃ g, Room d.memory g n ∧ f ≤ g) ∧ Keeps M d.memory f := by
  obtain ⟨_,m,_,same,⟨wf,fp,lo,hi⟩,first,mem,ep,wr,p⟩ := digest_head fork ht room p
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 144) (by decide) rfl p
  obtain ⟨_,_,rfl,r,second,body⟩ := digestEncoding (M := (m.read 64 32).2) (f := f+192)
    (n := 160+(3*320+(192+n))) ht mem ep wr
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
    ⟨by mem_disch,fp,lo,hi⟩ a
  obtain ⟨st,⟨g,space,le⟩,third⟩ := finish_body fork hs r p
  rw [same,body] at st
  refine ⟨st,⟨g,space,by omega⟩,?_⟩
  intro i l u
  have h := Nat.le_trans u (Nat.le_add_right f 192)
  rw [third i l (by omega),second i l h,← first i l u]
  rfl

/-- Two group heads, ABI body, domain, issuer lookup and signed statement. -/
def editDigestSpace := 192 + 352 + 160 + 3*320 + 192

theorem edit_digest_bytes {role : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (hrole : role ≤ 1) (room : Room M f (editDigestSpace+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_12e9_c61 (.returned d)) :
    d.stack = Nat.toB256 (editHash s (sto b s.currentTarget) role) :: S ∧ (∃ g, Room d.memory g n ∧ f ≤ g) ∧ Keeps M d.memory f := by
  rw [show editDigestSpace+n = 192+(352+(160+(3*320+(192+n)))) by unfold editDigestSpace; omega] at room
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at zero p
    have eq : role = 0 := by omega
    subst role
    exact digest_path fork hs ht room p
  walk 2 at p
  onorm at nonzero p
  have eq : role = 1 := by omega
  subst role
  exact digest_path fork hs ht room p

end Blanc.Lift.FlatSafeOwner.Edit
