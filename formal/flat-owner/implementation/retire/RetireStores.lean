import FlatV.RetirePacking
import FlatV.DigestMemory
import FlatV.RetireDecode

/-! The head write of `retireGroup` (`groups[e][group] = Head(0, epoch, 0)`) and the
`GroupRetired` event. The era is `era()` and the old epoch is `_head(e, group).epoch`,
which is the stored epoch also for group 0's genesis head. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def groupRetiredLog (s : Sevm) (group epoch : Nat) : Log :=
  ⟨s.currentTarget,[Nat.toB256 0x4c1cf580b7d1bf3375535ce3c2c56582e0361bd4313306be7a3730758214bc20,
    Nat.toB256 group],(Nat.toB256 epoch).toBytes⟩

/-- The head of `group` in the current era. -/
def headKey (s : Sevm) (b : Devm) (group : Nat) :=
  headSlot (eraWord (sto b s.currentTarget)) group

/-- The packed second head word: the new epoch, writes cleared, the upper half kept. -/
theorem packHead {x n : Nat} (hx : x < 2^256) (hn : n < 2^64) :
    (Nat.toB256 n ||| Nat.toB256 (x &&&
      115792089237316195423570985008687907852929702298719625575994209400481361428480) ||| Nat.toB256 0) =
      Nat.toB256 (2^128 * (x / 2^128) + n) := by
  have hi : x &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480 =
      2^128 * (x / 2^128) := by
    rw [show 115792089237316195423570985008687907852929702298719625575994209400481361428480 =
      (2^128-1)*2^128 by decide, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]
  rw [hi]
  apply B256.toNat_inj
  rw [B256.toNat_or, B256.toNat_or, toNat_toB256', toNat_toB256', toNat_toB256', toNat_toB256',
    Nat.zero_mod, Nat.or_zero, Nat.mod_eq_of_lt (by omega : n < 2^256),
    Nat.mod_eq_of_lt (by omega : 2^128 * (x / 2^128) < 2^256), Nat.mod_eq_of_lt (by omega),
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : n < 2^128)]

/-- From the return of `_verify` to the call `_manager(survivor)`: `era()`, `_head(e, group)`,
the checked increment and the two stores. -/
theorem storeHead {survivor sp group signer f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384+n)) (hg : group < 2^64)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 survivor :: Nat.toB256 sp :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0df8_c93 (.done (.returned d))) :
    ∃ u m g fe, Effect s b u (headKey s b group) ∧ u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧
      Room m fe (12000+n) ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 5709 :: Nat.toB256 survivor :: Nat.toB256 3766 ::
        Nat.toB256 (1 + epochOf s b (headKey s b group)) :: Nat.toB256 (eraWord (sto b s.currentTarget)) ::
        Nat.toB256 survivor :: Nat.toB256 sp :: Nat.toB256 group :: Nat.toB256 signer :: tag :: S) m g)
        (SFunc.callNext 119 t_0eb6_c93) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := p0
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 112) (by decide) rfl p
  have log1 := silentCall (k := 112) (by decide) rfl e
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  clear e
  have ew := eraWord_pos (sto b s.currentTarget)
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 172) (by decide) rfl p
  have log2 := silentCall (k := 172) (by decide) rfl e
  obtain ⟨a2,m2,_,hp,f2,sa2,rfl,hin,r2,l2,u2,k2⟩ := headRun (n := 12096+n) fork ⟨wf,fp,lo,by omega⟩ ew.2 hg e
  clear e
  have ep := hin.epoch
  have hh := hin.hi
  have hl := hin.lo
  have h2 := r2.high
  have wf2 := r2.wf
  have fp2 := r2.free
  unfold mword at ep
  ow at p
  mnorm [Nat.add_comm 32 hp, ep] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 173) (by decide) rfl p
  obtain ⟨_,rfl,bound⟩ := addRun e
  clear e
  have st1 : sto a1 = sto b := sto_state sa1
  have st2 : sto a2 = sto b := (sto_state sa2).trans st1
  simp only [headWords_epoch, st1] at bound p
  ow at p
  mnorm [fp2, mask64, List.set] at p
  okec at p
  ow at p
  okec at p
  ow at p
  mnorm [fp2, List.set, scratch, mask64] at p
  have x1 := sto_lt b s.currentTarget (headKey s b group + 1)
  simp only [headKey, headSlot, Nat.reducePow, Nat.one_mod, Nat.mod_mod] at bound x1
  have diff : (mapSlot group (mapSlot (eraWord (sto b s.currentTarget)) 2) + 1) % 2^256 ≠
      mapSlot group (mapSlot (eraWord (sto b s.currentTarget)) 2) % 2^256 := by omega
  simp only [Nat.reducePow] at diff
  simp only [sto_afterSstore, Nat.reducePow, ite_eq_right diff, st2, headSlot] at p
  simp only [packHead x1 bound] at p
  refine ⟨?u,?m,?g,f2+96,?_,?_,?code,?_,?_⟩
  all_goals try (simp only [epochOf, headKey, headSlot, Nat.reducePow]; exact p)
  case code =>
    intro x
    simp only [afterSstore_getCode, afterSload_getCode]
    unfold Devm.getCode Devm.getAcct
    rw [sa2.trans sa1]
  rotate_left 2
  · exact ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  swap
  · have l1 : (St a1 (Nat.toB256 (eraWord (sto b s.currentTarget)) :: Nat.toB256 0 :: Nat.toB256 survivor ::
        Nat.toB256 sp :: Nat.toB256 group :: Nat.toB256 signer :: tag :: S) M _).logs = b.logs := log1
    simp only [afterSstore_logs, afterSload_logs]
    exact log2.trans l1
  unfold headKey headSlot
  have hW : 2^128 * (sto b s.currentTarget (mapSlot group (mapSlot (eraWord (sto b s.currentTarget)) 2) + 1) / 2^128) +
      (1 + sto b s.currentTarget (mapSlot group (mapSlot (eraWord (sto b s.currentTarget)) 2) + 1) % 2^64) < 2^256 := by
    omega
  simp only [Nat.reducePow] at hW
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [epochOf, Nat.reducePow]
    omega
  all_goals simp only [epochOf, sto_afterSstore, sto_afterSload, Nat.reducePow, ite_eq_right (Ne.symm diff),
    ite_eq_right diff,
    ite_true, Nat.zero_mod, st2, Nat.mod_eq_of_lt hW]
  · omega
  · omega
  · omega
  · intro i hi hj
    rw [ite_eq_right hj, ite_eq_right hi]

/-- After `_manager(survivor)`: `emit GroupRetired(group, epoch)` and the return. -/
theorem emitTail {x era survivor sp group signer f n : Nat} (room : Room M f (32+n))
    (hx : x < 2^64) (hg : group < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 x :: Nat.toB256 era :: Nat.toB256 survivor :: Nat.toB256 sp ::
      Nat.toB256 group :: Nat.toB256 signer :: tag :: S) M G) t_0eb6_c93 (.done (.returned d))) :
    d.state = b.state ∧ d.logs = b.logs ++ [groupRetiredLog s group x] := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  mnorm [fp, mask64] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  mnorm [fp, sub_eq, Nat.add_sub_cancel] at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  refine ⟨rfl,?_⟩
  show (b.addLog _).logs = _
  rw [Devm.addLog_logs]
  rfl

end Blanc.Lift.FlatSafeOwner
