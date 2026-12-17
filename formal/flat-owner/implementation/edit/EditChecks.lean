import FlatV.EditRows
import FlatV.EditValid
import FlatV.RetireVerify

/-! The grant's `_verify(issuer.key, editDigest(signer, target, next, false, grant.deadline), 0,
grant.proof)` and the states after a verifier call. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

/-- A state after verifier calls: the entry's storage, and every nonempty code kept. Blanc's
static-call frame does not keep empty code, so values that read the owner's code (the genesis
key) are stated at such a state. -/
structure Alike (a b : Devm) : Prop where
  stor : a.getStor = b.getStor
  code : ∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z

theorem Alike.refl (a : Devm) : Alike a a := ⟨rfl, fun _ _ => rfl⟩

theorem Alike.of_state {a : Devm} (h : a.state = b.state) : Alike a b :=
  ⟨fromState h, fun z _ => getCode_of_state h z⟩

theorem Alike.trans {a c : Devm} (h : Alike a b) (g : Alike c a) : Alike c b :=
  ⟨g.stor.trans h.stor, fun z hz => (g.code z (by rw [h.code z hz]; exact hz)).trans (h.code z hz)⟩

theorem Alike.sto {a : Devm} (h : Alike a b) : sto a s.currentTarget = sto b s.currentTarget :=
  funext (sto_of_stor (congrFun h.stor) s.currentTarget)

/-- With the owner's code nonempty at `b`, the genesis key reads the same. -/
theorem Alike.material {a : Devm} (h : Alike a b) (own : (selfCode s b).toList ≠ []) :
    genesisMaterial s a = genesisMaterial s b := by
  unfold genesisMaterial
  rw [show selfCode s a = selfCode s b from h.code _ own]

theorem Alike.editHash_eq {a : Devm} (h : Alike a b) (own : (selfCode s b).toList ≠ []) (role deadline : Nat) :
    editHash s a role deadline = editHash s b role deadline := by
  unfold editHash planWord rowView rawRow genesisData headOf
  simp only [h.sto, h.material own]

/-- The grant check: the verifier accepted the edit digest (role 0) for the issuer's key,
stored by `rowAt(signer)` at `y`, over the grant's proof slice. -/
def Answer (s : Sevm) (b : Devm) : Prop :=
  ∃ (row : Devm) (m : Mem) (x y f1 : Nat), row.state = b.state ∧ RowAt m 128 f1 x y (lookup s b 4) ∧
    VerifiedAt s row m y (editHash s b 0 (grantDeadline s)) 0 (grantPtr s) (grantLen s)

/-- `edit`'s body up to the branch on `next.profile`: the deadline, `_allowed`, and the grant's
verifier call. -/
theorem untilBranch {f : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384 + (editDigestSpace + (verifySpace + n)))) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_108a_c87 (.returned d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧
    (s.data.length < 2^256 → (grantPtr s).toNat + (grantLen s).toNat < 2^256) ∧ Allowed s b ∧ Answer s b ∧
    ∃ a m g x y f1 fe, Alike a b ∧ a.logs = b.logs ∧ RowAt m f f1 x y (lookup s b 4) ∧ f1 ≤ fe ∧ Room m fe n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 (if (lookup s b 36).stamp = 0 then 1 else 0) :: Nat.toB256 x ::
        Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_10f1_c87 (.done (.returned d)) := by
  have lo := room.low
  obtain ⟨now,dl,span,allowed,a,m,g,x,y,f1,f2,sa,la,at1,l12,r2,p⟩ := untilGrant (n := verifySpace+n) fork room hs ht run
  obtain ⟨_,_,e,p⟩ := call (k := 122) (by decide) rfl p
  have log := silentCall (k := 122) (by decide) rfl e
  have qlo := at1.qlo
  have qhi := at1.qhi
  obtain ⟨ver,a2,m2,g2,fe,st2,code2,rfl,r3,l3,k3⟩ := verifyAtRun fork (by omega) (by omega) r2 e
  clear e
  refine ⟨now, dl, span, allowed, ⟨a, m, x, y, f1, sa, at1.widen lo le_rfl, ver⟩, a2, m2, g2, x, y, f1, fe,
    (Alike.of_state sa).trans ⟨st2, code2⟩, ?_, at1.keep lo (fun i a h => k3 i a (by omega)), by omega, r3, p⟩
  have e2 : a2.logs = a.logs := log
  rw [e2, la]

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.untilBranch
