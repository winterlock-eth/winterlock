import FlatV.EditDomain

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {free G u : Nat} {tag : B256} {S : List B256}

def configHash (s : Sevm) (w : Nat → Nat) (id : Nat) :=
  statementWord (domainWord s (w 1)) 0 (cdw s 4) (lookupData w (cdw s 4)).stamp
    (Hk (be 32 id ++ be 32 (cdw s 228)))

private theorem statement (fork : CoveredFork s.benvStat.fork) (hr : cdw s 4 < 2^128)
    (room : Room M free (1536+u))
    (run : SFunc.Run prog s (St b (Nat.toB256 (96+free) :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 0 :: tag :: S) M G) t_083a_c126 (.returned d)) :
    d.stack = Nat.toB256 (statementWord (domainWord s (sto b s.currentTarget 1)) 0 (cdw s 4)
      (lookupData (sto b s.currentTarget) (cdw s 4)).stamp (kec (M.read (free+32) 64).1)) :: S ∧
      Space d.memory u ∧ Keeps M d.memory free := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  rw [fp] at p
  onorm at p
  have size := lengthWord free
  simp only [Nat.reducePow] at size
  simp only [size] at p
  simp only [Nat.add_comm 32 free,Nat.add_comm 96 free] at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at p
  obtain ⟨_,_,r,first,p⟩ := hashDomain (f := free+96) (n := 320+(320+(320+(192+u))))
    (run := p) ⟨by mem_disch,by mem_simp,by omega,by omega⟩ fork
  obtain ⟨st,⟨g,space,_⟩,last⟩ := digestFinish fork hr r p
  have eq : sto (afterSload s b (Nat.toB256 1)) s.currentTarget = sto b s.currentTarget :=
    funext (sto_afterSload s b _ s.currentTarget)
  rw [eq] at st
  refine ⟨st,⟨g,space⟩,?_⟩
  intro i l h
  rw [last i l (by omega),first i l (by omega)]
  unfold mword
  mem_simp

/-- The public getter receives the flag directly after the identifier.
The mutating entry point receives it after a full profile. -/
def configHashWith (s : Sevm) (w : Nat → Nat) (id enabled : Nat) :=
  statementWord (domainWord s (w 1)) 0 (cdw s 4) (lookupData w (cdw s 4)).stamp
    (Hk (be 32 id ++ be 32 enabled))

theorem digestWith {id enabled : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M free (1536+u))
    (hr : cdw s 4 < 2^128) (flag : enabled ≤ 1)
    (run : SFunc.Run prog s (St b (Nat.toB256 (enabled) :: Nat.toB256 id ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1097_c67 (.returned d)) :
    d.stack = Nat.toB256 (configHashWith s (sto b s.currentTarget) id enabled) :: S ∧
      Space d.memory u ∧ Keeps M d.memory free ∧ d.getStor = b.getStor := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  simp only [fp,List.set] at p
  onorm at p
  have bool : (if ¬enabled = 0 then 1 else 0) = enabled := by split <;> omega
  rw [bool,show 64 + (32 + free) = 96 + free by omega,Nat.add_comm 32 free] at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 126) (by decide) rfl p
  obtain ⟨word,space,keep⟩ := statement (u := u) fork hr (run := a)
    ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
  simp (disch := mem_disch) only [read_64,read_write_disj,read_write_word,
    ← toU8_append,kec_toU8] at word
  rw [St.self word rfl] at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have same := Edit.unchanged (k := 67) fork (by decide) rfl run
  refine ⟨rfl,space,?_,same⟩
  intro i l h
  rw [St.memory,keep i l h]
  unfold mword
  mem_simp

/-- Configuration uses operation zero and commits to the profile identifier
and enable flag under the current issuer stamp and member domain. -/
theorem digest {id : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M free (1536+u))
    (hr : cdw s 4 < 2^128) (flag : cdw s 228 ≤ 1)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 228) :: Nat.toB256 id ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1097_c67 (.returned d)) :
    d.stack = Nat.toB256 (configHash s (sto b s.currentTarget) id) :: S ∧
      Space d.memory u ∧ Keeps M d.memory free ∧ d.getStor = b.getStor := by
  exact digestWith fork room hr flag run

end Blanc.Lift.FlatSafeOwner.Config
