import FlatV.SignDefs
import FlatV.EditDomain

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {free G u : Nat} {tag : B256} {S : List B256}

def voteBytes (s : Sevm) (asked : Nat) (n : B256) :=
  be 32 (row s) ++ be 32 (account s) ++ be 32 asked ++
  be 32 (if kind s = 2 then 1 else 0) ++ be 32 n.toNat ++
  be 32 (if kind s = 2 then 0 else kind s)

def approvalDigest (s : Sevm) (w : Nat → Nat) (asked : Nat) (n : B256) :=
  statementWord (domainWord s (w 1)) 6 (row s) (lookupData w (row s)).stamp (Hk (voteBytes s asked n))

private theorem bodyLength (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (f+224) - f) % 2^256 - 32) = Nat.toB256 192 := by
  rw [show 2^256 + (2^256 + (f+224) - f) % 2^256 - 32 = 2^256 + 192 by omega, ← toB256_mod]
  rfl

theorem statementAt {z : Nat} (fork : CoveredFork s.benvStat.fork) (hr : z < 2^128)
    (room : Room M free (1536+u))
    (run : SFunc.Run prog s (St b (Nat.toB256 (free+224) :: Nat.toB256 z ::
      Nat.toB256 6 :: tag :: S) M G) t_083a_c126 (.returned d)) :
    d.stack = Nat.toB256 (statementWord (domainWord s (sto b s.currentTarget 1)) 6 z
        (lookupData (sto b s.currentTarget) z).stamp (kec (M.read (free+32) 192).1)) :: S ∧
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
  have size := bodyLength free
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 free] at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at p
  obtain ⟨_,_,r,first,p⟩ := hashDomain (f := free+224) (n := 320+(320+(320+(192+u))))
    (run := p) ⟨by mem_disch,by mem_simp,by omega,by omega⟩ fork
  obtain ⟨st,⟨g,space,le⟩,last⟩ := digestFinish fork hr r p
  have eq : sto (afterSload s b (Nat.toB256 1)) s.currentTarget = sto b s.currentTarget :=
    funext (sto_afterSload s b _ s.currentTarget)
  rw [eq] at st
  refine ⟨st,⟨g,space⟩,?_⟩
  intro i l h
  rw [last i l (by omega), first i l (by omega)]
  unfold mword
  mem_simp

/-- The shared statement helper reads the current stamp at the decoded
envelope row. The approval operation has enum value 6. -/
theorem statement (fork : CoveredFork s.benvStat.fork) (hr : row s < 2^128)
    (room : Room M free (1536+u))
    (run : SFunc.Run prog s (St b (Nat.toB256 (free+224) :: Nat.toB256 (row s) ::
      Nat.toB256 6 :: tag :: S) M G) t_083a_c126 (.returned d)) :
    d.stack = Nat.toB256 (statementWord (domainWord s (sto b s.currentTarget 1)) 6 (row s)
        (lookupData (sto b s.currentTarget) (row s)).stamp (kec (M.read (free+32) 192).1)) :: S ∧
      Space d.memory u ∧ Keeps M d.memory free := by
  exact statementAt fork hr room run

end Blanc.Lift.FlatSafeOwner.Sign
