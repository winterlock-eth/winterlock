import FlatV.EditPermission
import FlatV.EditLogFrame
import FlatV.EditFront
import FlatV.EditDigest
import FlatV.RetireBody

/-! `edit`'s body (entry 87) up to the grant's verifier call: `_current(grant.deadline)`,
`rowAt(signer)`, the target's stamp, `_allowed`, `editDigest(.., false, grant.deadline)` and
the grant's proof slice. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

theorem untilGrant {f : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384 + (editDigestSpace + n))) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_108a_c87 (.returned d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧
    (s.data.length < 2^256 → (grantPtr s).toNat + (grantLen s).toNat < 2^256) ∧ Allowed s b ∧
    ∃ a m g x y f1 f2, a.state = b.state ∧ a.logs = b.logs ∧
      RowAt m f f1 x y (lookup s b 4) ∧ f1 ≤ f2 ∧ Room m f2 n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 5933 :: grantLen s :: grantPtr s :: Nat.toB256 0 ::
        Nat.toB256 (editHash s b 0 (grantDeadline s)) :: Nat.toB256 y :: Nat.toB256 4337 ::
        Nat.toB256 (if (lookup s b 36).stamp = 0 then 1 else 0) :: Nat.toB256 x ::
        Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        (SFunc.callNext 122 t_10f1_c87) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,dl⟩ := deadlineArg e
  clear e
  change grantDeadline s < 2^64 at dl
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 168) (by decide) rfl p
  obtain ⟨_,rfl,now⟩ := currentRun e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 100) (by decide) rfl p
  obtain ⟨a1,m1,_,x,y,f1,sa1,rfl,at1,r1,l1,u1,k1⟩ := rowLookup (n := 8192+(editDigestSpace+n)) fork
    ⟨wf,fp,lo,by omega⟩ hs e
  have log1 := silentCall (k := 100) (by decide) rfl e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 100) (by decide) rfl p
  obtain ⟨a2,m2,_,x2,y2,f2,sa2,rfl,at2,r2,l2,u2,k2⟩ := rowLookup (n := editDigestSpace+n) fork r1 ht e
  have log2 := silentCall (k := 100) (by decide) rfl e
  clear e
  rw [rowView_state sa1] at at2
  have st2 := at2.stamp
  have pt1 := (at1.keep lo k2).ptr
  unfold mword at st2 pt1
  rw [Nat.add_comm x2 32] at st2
  have b1 := at1.hi
  have b2 := at2.hi
  have h2 := r2.high
  have ex : x % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = x := by omega
  have ex2 : (32 + x2) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = 32 + x2 := by omega
  ow at p
  simp only [List.set] at p
  mnorm [st2, pt1] at p
  obtain ⟨D,Y,_,_,len,⟨_,e⟩,p⟩ := skip (k := 169) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  have log3 := silentCall (k := 169) (by decide) rfl e
  have sa3 := allowed_state e
  have k12 : Keeps m1 ((m2.extend (32 + x2) 32).extend x 32) f1 := by
    intro i a h
    rw [← k2 i a h]
    unfold mword
    mem_simp
  have at1' := at1.keep lo k12
  have h1 := r1.high
  have hl : (rowView s b (cdw s 36)).stamp < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := (rowView_fields s b (cdw s 36)).2.2.2
  have wf2 := r2.wf
  have allowed := allowedRun (b := b) hs ht at1' (by omega) (by
    intro h
    by_contra c
    apply h
    rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hl]; exact c)]
    rfl) e
  obtain ⟨r3,k3⟩ := allowed_memory (f := f2) (n := editDigestSpace+n)
    ⟨by mem_disch, by mem_simp; exact r2.free, r2.low, r2.high⟩ e
  clear e
  simp only [List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons,
    List.drop_zero] at p
  have at3 := at1'.keep lo (fun i a h => k3 i a (by omega))
  have pt3 := at3.ptr
  unfold mword at pt3
  have wf3 := r3.wf
  have fp3 := r3.free
  ow at p
  mnorm [pt3] at p
  obtain ⟨_,_,e,p⟩ := call (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,_⟩ := deadlineArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 80) (by decide) rfl p
  simp only [List.set] at e p
  have log4 := silentCall (k := 80) (by decide) rfl e
  obtain ⟨a4,m4,_,f4,sa4,rfl,r4,l4,u4,k4⟩ := edit_digest_bytes (n := n) fork hs ht (by decide)
    ⟨by mem_disch, by mem_simp; exact fp3, r3.low, r3.high⟩ e
  clear e
  have sD : D.state = b.state := sa3.trans (sa2.trans sa1)
  rw [editHash_state sD] at p
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 121) (by decide) rfl p
  onorm at e
  have span := fun (data : s.data.length < 2^256) => readSlice_span data e
  obtain ⟨_,rfl⟩ := readSlice e
  clear e
  ow at p
  have dmod : grantDeadline s % 2^64 = grantDeadline s := Nat.mod_eq_of_lt dl
  refine ⟨by rw [← dmod]; exact now, dl, span, allowed, a4, m4, _, x, y, f1, f4, sa4.trans sD, ?_,
    at3.keep lo (fun i a h => by rw [k4 i a (by omega)]; unfold mword; mem_simp), by omega, r4, p⟩
  have e4 : a4.logs = D.logs := log4
  have e3 : D.logs = a2.logs := log3
  have e2 : a2.logs = a1.logs := log2
  have e1 : a1.logs = b.logs := log1
  rw [e4, e3, e2, e1]

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.untilGrant
