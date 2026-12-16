import FlatV.EditRegister
import FlatV.EditHistoryRoot
import FlatV.EditPossession

/-! The installing branch from its join (entry 22) to the manager check (entry 23):
copy `next`, `historyRoot(signer)`, the issuer's stamp and `Registration.fact(1, issuer.profile)`,
then `_install(target, next, root, issuer.stamp, authority, extra)`. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {a b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

def joinSpace := 192 + (4096 + (128 + installSpace))

theorem installPath {base xp yp : Nat} {r : RowData} {empty : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (joinSpace + n)) (ht : cdw s 36 < 2^128)
    (row : RowAt M base f xp yp r) (low : 128 ≤ base)
    (p : SFunc.RunCut prog s [] (St a (Nat.toB256 (acceptance s) :: empty :: Nat.toB256 xp ::
      Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 :: Nat.toB256 (grantPos s) :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_139d_c22 (.done (.returned d))) :
    Fits s 68 ∧ factHash 1 r.id ≠ 0 ∧
    ∃ c u m g fe, c.state = a.state ∧ c.logs = a.logs ∧
      Installed s c u (cdw s 36) (keyWord s 68) (historyOf s a (cdw s 4)) r.stamp (factHash 1 r.id) (acceptance s) ∧
      Room m fe n ∧ f ≤ fe ∧
      SFunc.RunCut prog s [] (St u (empty :: Nat.toB256 xp :: Nat.toB256 (cdw s 324) :: sliceLen s 292 ::
        slicePtr s 292 :: Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) m g) t_13d5_c23 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  unfold joinSpace at room
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 132) (by decide) rfl p
  onorm at e
  obtain ⟨m1,_,rfl,fits,key⟩ := copy (n := 4096 + (128 + (installSpace + n))) fp e
  clear e
  obtain ⟨kat,r1,k1⟩ := key ⟨wf,fp,lo,by omega⟩
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 95) (by decide) rfl p
  onorm at e
  obtain ⟨a2,m2,g2,f2,sa2,la2,rfl,r2,l2,u2,k2⟩ := historyRun (n := 128 + (installSpace + n)) fork (cdw_lt s 4) r1 e
  clear e
  have row2 := row.keep low (k1.thenKeep k2 (by omega))
  have wf2 := r2.wf
  have rs := row2.stamp
  have rp := row2.ptr
  have ri := row2.id
  unfold mword at rs rp ri
  have xh := row2.hi
  have yh := row2.qhi
  have hx : xp % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = xp :=
    Nat.mod_eq_of_lt (by omega)
  have hx32 : (xp + 32) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = xp + 32 :=
    Nat.mod_eq_of_lt (by omega)
  have hy : (Nat.toB256 yp).toNat = yp := by
    rw [toNat_toB256']
    omega
  ow at p
  mnorm [] at p
  simp only [hx, hx32, rs, rp, hy, ri, List.set] at p
  obtain ⟨_,_,e,p⟩ := call (k := 135) (by decide) rfl p
  obtain ⟨m3,_,rfl,r3,k3,fnz⟩ := grant (n := installSpace + n)
    ⟨by mem_disch, by mem_simp; exact r2.free, r2.low, r2.high⟩ e
  clear e
  have k3' : Keeps m2 m3 f2 := fun i a h => (k3 i a h).trans (by unfold mword; mem_simp)
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 136) (by decide) rfl p
  have kat3 := (kat.transport k2 (by omega) le_rfl).transport k3' (by omega) (by omega)
  obtain ⟨u,m4,g4,f4,rfl,inst,r4,l4,_,_⟩ := installRun fork r3 ht (by omega) (by omega) kat3.generic fits.generic
    (fun j => cdw_lt s _) e
  clear e
  walk 2 at p
  exact ⟨fits, fnz, a2, u, m4, _, f4, sa2, la2, inst, r4, by omega, p⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installPath
