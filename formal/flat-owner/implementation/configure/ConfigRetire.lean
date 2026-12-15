import FlatV.ConfigFinish
import FlatV.EditPack

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

def wrRetire (id : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % 2^256 = mapSlot id 6 % 2^256 then put 0 8 (w (mapSlot id 6)) 1 else w j

private theorem mark {x : Nat} (hx : x < 2^256) :
    (1 ||| (115792089237316195423570985008687907853269984665640564039457584007913129639680
      &&& x) % 2^256) % 2^256 = put 0 8 x 1 := by
  change (1 ||| (((2^248 - 1) * 2^8) &&& x) % 2^256) % 2^256 = _
  rw [Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^8 < 2^248),
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega : 2^8 * (x / 2^8) < 2^256),
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2^8)]
  unfold put
  omega

/-- Retirement sets only the low byte of the profile's tombstone and
checks the survivor against that updated storage. -/
theorem retire (fork : CoveredFork s.benvStat.fork) (sur : cdw s 292 < 2^128)
    (space : Space M 50000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_066b_c85 (.done (.returned d))) :
    sto d s.currentTarget = wrRetire id (sto b s.currentTarget) ∧
      Manager s d (Nat.toB256 (cdw s 292)) ∧ d.logs = b.logs ++ [configuredLog s id] := by
  have hS := fork.shanghaiOnwards
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  ow at p
  okec at p
  walk 8 at p
  onorm at p
  simp only [scratch] at p
  obtain ⟨same,mgr,events⟩ := finish (id := id) fork sur (p := p)
    ⟨f,by mem_disch,by mem_simp; exact fp,lo,by omega⟩
  simp only [afterSstore_logs,afterSload_logs] at events
  refine ⟨?_,mgr,events⟩
  funext j
  rw [sto_of_stor (congrFun same)]
  rw [← toB256_toNat (Nat.toB256 1 ||| _),B256.toNat_or,toNat_toB256',toNat_toB256',
    Nat.mod_eq_of_lt (by decide : 1 < 2^256)]
  simp only [sto_afterSstore,sto_afterSload,wrRetire]
  rw [mark (sto_lt ..)]

end Blanc.Lift.FlatSafeOwner.Config
