import FlatV.ResetGuard
import FlatV.ResetVerify
import FlatV.ResetAccept

/-! The reset body from dispatch through both verifier calls. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm}

/-- What the compiled checks before any write establish, on the entry state. -/
structure Authorized (s : Sevm) (b : Devm) : Prop where
  signer : cdw s 4 < 2^128
  releaseOpen : s.benvStat.time.toNat ≤ releaseDeadline s
  releaseBound : releaseDeadline s < 2^64
  acceptOpen : s.benvStat.time.toNat ≤ acceptDeadline s
  acceptBound : acceptDeadline s < 2^64
  power : Power s b
  guarded : Guarded s b
  era : cdw s 36 < 2^64
  row : cdw s 68 < 2^128
  /-- Entry 121's bound checks on both proof slices (for calldata shorter than 2^256). -/
  releaseSpan : s.data.length < 2^256 →
    (ptrAt s (releasePos s)).toNat + (lenAt s (releasePos s)).toNat < 2^256
  acceptSpan : s.data.length < 2^256 →
    (ptrAt s (acceptPos s)).toNat + (lenAt s (acceptPos s)).toNat < 2^256
  release : Released s b
  acceptance : Consented s b

/-- Memory the reset body needs after both verifies: facts, `_begin` and the final manager check. -/
def tailSpace : Nat := 128 + 4096 + 128 + 128 + (544 + 6368) + 8960

theorem pathSpace : 128 + (issuerSpace + (576 + (digestSpace + (verifySpace + (512 + (digestSpace +
    (verifySpace + tailSpace))))))) ≤ 128 + entrySpace := by
  unfold issuerSpace managerSpace digestSpace verifySpace abiSpace tailSpace entrySpace
  omega

/-- Both signatures are checked before any storage write: the release on the entry state and the
acceptance on a state with the entry's storage and nonempty code. -/
theorem path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ ∃ o m g f fb f1 x y t rest raw, o.getStor = b.getStor ∧
      (∀ z, (b.getCode z).toList ≠ [] → o.getCode z = b.getCode z) ∧ o.logs = b.logs ∧
      d.state = raw.state ∧ d.logs = raw.logs ∧
      RowAt m fb f1 x y (rowView s b (cdw s 4)) ∧ 128 ≤ fb ∧ f1 ≤ f ∧ Room m f tailSpace ∧
      SFunc.RunCut prog s [] (St o (Nat.toB256 (eraWord (sto b s.currentTarget)) :: Nat.toB256 x ::
        Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
        t :: rest) m g) t_0881_c124 (.done (.returned raw)) := by
  obtain ⟨b0,g0,M,t,rest,raw,s0,sd,l0,ld,hs,hr,ha,room,main⟩ := dispatch image fresh fork sel run
  have p := main.cut
  clear main
  obtain ⟨now1,dl1,now2,dl2,power,a1,m1,g1,x,y,f1,fe1,sa1,la1,at1,le1,u1,r1,p⟩ :=
    issuer (n := 576 + (digestSpace + (verifySpace + (512 + (digestSpace + (verifySpace + tailSpace))))))
      fork hs ⟨room.wf,room.free,room.low,Nat.lt_of_le_of_lt pathSpace (by have := room.high; omega)⟩ p
  obtain ⟨guarded,a2,m2,g2,fe2,sa2,la2,at2,r2,l2,u2,p⟩ :=
    guard fork (by rwa [rowView_state sa1]) (le_refl _) le1 r1 p
  have q2 : a2.state = b.state := (sa2.trans sa1).trans s0
  obtain ⟨released,era,row,span1,a3,m3,g3,fe3,st3,code3,la3,at3,r3,l3,p⟩ :=
    release fork hs hr dl1 (by rwa [rowView_state sa2]) (le_refl _) (by omega) r2 p
  obtain ⟨m4,g4,r4,k4,plan4,root4,_,_,p⟩ := root r3 p
  have s3 : a3.getStor = b.getStor := st3.trans (fromState q2)
  have c3 : ∀ z, (b.getCode z).toList ≠ [] → a3.getCode z = b.getCode z := by
    intro z hz
    have e := getCode_of_state q2 z
    rw [code3 z (by rwa [e]), e]
  obtain ⟨consented,span2,a5,m5,g5,fe5,st5,code5,la5,r5,l5,k5,p⟩ :=
    accept (c := b) fork hs ha dl2 s3 c3 root4 (by omega) (by omega) r4 p
  rw [rowView_state q2] at at3
  have at5 : RowAt m5 128 f1 x y (rowView s b (cdw s 4)) :=
    at3.keep (le_refl _) (fun i lo hi => (k4.thenKeep k5 (by omega)) i lo (by omega))
  rw [sto_state (sa1.trans s0)] at p
  refine ⟨⟨hs,now1,dl1,now2,dl2,(Power.state s0).mp power,(Guarded.state (sa1.trans s0)).mp guarded,
    era,row,span1,span2,(Released.state q2).mp released,consented⟩,
    a5,m5,g5,fe5,128,f1,x,y,t,rest,raw,st5,code5,la5.trans (la3.trans (la2.trans (la1.trans l0))),
    sd,ld,at5,le_refl _,by omega,r5,p⟩

end Blanc.Lift.FlatSafeOwner.Reset
