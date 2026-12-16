import FlatV.RetireFront
import FlatV.EditCalls

/-! The selector dispatch of `reset(uint128,(uint64,uint128,bytes32,bytes32),(uint64,bytes),(uint64,bytes))`,
its argument decoding (entry 108) and the call into the function body (entry 109).
The plan is a static struct of four words at calldata 36; release and acceptance are
`Signed{uint64 deadline; bytes proof}` structs at the offsets in words 164 and 196. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector : Nat := 0x195bdf67

/-- Start of the release's `Signed` struct. -/
def releasePos (s : Sevm) := 4 + cdw s 164
/-- Start of the acceptance's `Signed` struct. -/
def acceptPos (s : Sevm) := 4 + cdw s 196

/-- The deadline word of the `Signed` struct at `a`. -/
def deadlineAt (s : Sevm) (a : Nat) := cdw s (a % 2^256)
/-- The proof of the `Signed` struct at `a`: length word, data pointer and bytes. -/
def lenAt (s : Sevm) (a : Nat) := Nat.toB256 (cdw s ((a + cdw s ((a + 32) % 2^256)) % 2^256))
def ptrAt (s : Sevm) (a : Nat) := Nat.toB256 (a + cdw s ((a + 32) % 2^256) + 32)
def bytesAt (s : Sevm) (a : Nat) := s.data.sliceD (ptrAt s a).toNat (lenAt s a).toNat 0

def releaseDeadline (s : Sevm) := deadlineAt s (releasePos s)
def acceptDeadline (s : Sevm) := deadlineAt s (acceptPos s)

/-- The head check of the four-word calldata struct `Plan`: returns its start. -/
theorem structFour {a e : B256}
    (run : SFunc.Run prog s (St b (a :: e :: tag :: S) M G) t_3dc9_c176 (.returned d)) :
    ∃ g, d = St b (a :: S) M g := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

/-- Entry 108: the signer (checked to 128 bits), the plan's start 36 and the starts of
both `Signed` structs, whose offsets fit in 64 bits. -/
theorem decode
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3dd9_c108 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: S) M g ∧
      cdw s 4 < 2^128 ∧ cdw s 164 < 2^64 ∧ cdw s 196 < 2^64 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,st,p⟩ := Edit.call (k := 176) (by decide) rfl p
  onorm at st
  obtain ⟨_,rfl⟩ := structFour st
  ow at p
  obr p with off1
  ow at p
  obtain ⟨_,_,st,p⟩ := Edit.call (k := 166) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structTwo st
  ow at p
  obr p with off2
  ow at p
  obtain ⟨_,_,st,p⟩ := Edit.call (k := 166) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structTwo st
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  have b1 := cdw_lt s 164
  have b2 := cdw_lt s 196
  onorm at off1 off2 hd
  simp only [Nat.reducePow] at b1 b2 off1 off2 h1
  cases hd
  refine ⟨_,St.congrStack ?_,h1,by simp only [Nat.reducePow]; omega,by simp only [Nat.reducePow]; omega⟩
  simp only [List.set, releasePos, acceptPos]

theorem dispatch (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (_fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.state = b.state ∧ d.state = raw.state ∧ b'.logs = b.logs ∧ d.logs = raw.logs ∧
      cdw s 4 < 2^128 ∧ cdw s 164 < 2^64 ∧ cdw s 196 < 2^64 ∧
      Room M 128 entrySpace ∧ SFunc.Run prog s (St b' (Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) ::
        Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0682_c109 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [selector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨bad,_,p⟩
    all_goals try (onorm at bad; omega)
  ow at p
  obrto p with first
  swap
  · onorm at first
    omega
  ow at p
  obrto p with second
  · onorm at second
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := Edit.call (k := 108) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,h3⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := Edit.call (k := 109) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,h1,h2,h3,?_,main⟩
  refine ⟨by mem_disch,?_,by decide,by decide⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
