import FlatV.RetireGate
import FlatV.PresenceInstructions

/-! Follow all exits of the compiled presence predicate, including
the empty-dependency path and both code-size short circuits. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag ptr flag : B256} {S : List B256}

def addrWord (m : Mem) (p : B256) := Nat.toB256 (2^160-1) &&& mword m p.toNat

def DepMatches (b : Devm) (addr hash : B256) : Prop :=
  (addr = 0 ∧ hash = 0) ∨ (addr ≠ 0 ∧ CodeMatches b addr.toAdr hash)

private theorem leave {x y : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: x :: y :: tag :: S) M G)
      t_0855_c7 (.done (.returned d))) (ok : Good d) : flag ≠ 0 ∧ d.state = b.state := by
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨ok.ne (St.stack ..),rfl⟩

private theorem finishDep {x y : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: x :: y :: tag :: S) M G)
      t_164d_c24 (.done (.returned d))) (ok : Good d) : flag ≠ 0 ∧ d.state = b.state := by
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  exact leave p ok

/-- At PC 0x1501 the incoming flag carries the adapter result. A false
flag returns immediately. Success then depends on the optional verifier. -/
private theorem depGate {z : B256} (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (flag :: z :: ptr :: tag :: S) M G)
      t_15de_c23 (.done (.returned d))) (ok : Good d) :
    flag ≠ 0 ∧ d.state = b.state ∧
      DepMatches b (addrWord M (ptr + Nat.toB256 64)) (mword M (ptr + Nat.toB256 96).toNat) := by
  ow at p
  obrto p with good
  swap
  · exact ((leave p ok).1 (eqCheck_ne_zero good)).elim
  refine ⟨eqCheck_eq_zero good,?_⟩
  ow at p
  rcases ric_branch p with ⟨nonzero,_,p⟩ | ⟨zero,_,p⟩
  · ow at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_extcodesize fork step
    ow at p
    obrto p with sized
    swap
    · exact (sized (eqCheck_ne_zero (finishDep p ok).1)).elim
    ow at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,_,eq,rfl⟩ := hash_step step
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    obtain ⟨yes,state⟩ := leave p ok
    have result := eqCheck_ne_zero yes
    have size := eqCheck_eq_zero sized
    have nz := eqCheck_eq_zero nonzero
    onorm at result size nz
    rw [hash_warm] at result
    simp only [read_snd,read_extend, B256.add_comm (xs := Nat.toB256 64),
      B256.add_comm (xs := Nat.toB256 96)] at size result
    refine ⟨state.trans (eq.trans (temporalAccountAccessBase_state ..)),?_⟩
    refine Or.inr ⟨nz,code_matches ?_ result⟩
    onorm
    exact size
  · ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    have hash := eqCheck_ne_zero (ok.ne (St.stack ..))
    have z := eqCheck_ne_zero zero
    onorm at hash z
    simp only [read_snd,read_extend,B256.add_comm (xs := Nat.toB256 96)] at hash
    exact ⟨rfl,Or.inl ⟨z,hash⟩⟩

theorem dep_transport {a : Devm} {x hash : B256}
    (eq : a.state = b.state) (h : DepMatches a x hash) : DepMatches b x hash := by
  rcases h with none | ⟨nz,code⟩
  · exact Or.inl none
  · exact Or.inr ⟨nz,code_transport eq code⟩

/-- The check at PC 0x14bd preserves the account state even though its
code accesses can warm accounts. A true return authenticates both pins. -/
theorem presence_run (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (ptr :: tag :: S) M G) t_159a_c102 (.returned d))
    (ok : Good d) : d.state = b.state ∧
    CodeMatches b (addrWord M ptr).toAdr (mword M (ptr + Nat.toB256 32).toNat) ∧
    DepMatches b (addrWord M (ptr + Nat.toB256 64)) (mword M (ptr + Nat.toB256 96).toNat) := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_extcodesize fork step
  ow at p
  obrto p with sized
  swap
  · exact (sized (eqCheck_ne_zero (depGate fork p ok).1)).elim
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,eq,rfl⟩ := hash_step step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_eq step
  obtain ⟨accepted,state,dep⟩ := depGate fork p ok
  have result := eqCheck_ne_zero accepted
  have size := eqCheck_eq_zero sized
  onorm at result size
  rw [hash_warm] at result
  have same := eq.trans (temporalAccountAccessBase_state ..)
  have deps := dep_transport same dep
  simp only [addrWord,mword,read_snd,read_extend] at deps
  simp only [read_snd,read_extend] at result
  refine ⟨state.trans same,code_matches ?_ result,deps⟩
  onorm
  exact size

theorem presence_check (fork : CoveredFork s.benvStat.fork) (h : Present s b ptr M) :
    CodeMatches b (addrWord M ptr).toAdr (mword M (ptr + Nat.toB256 32).toNat) ∧
    DepMatches b (addrWord M (ptr + Nat.toB256 64)) (mword M (ptr + Nat.toB256 96).toNat) := by
  obtain ⟨_,_,_,_,run,ok⟩ := h
  exact (presence_run fork run ok).2

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.presence_check
