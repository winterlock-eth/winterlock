import FlatV.RetireFront
import FlatV.EditLogFrame
import FlatV.DigestMemory
import FlatV.RetireManager
import FlatV.RetireVerify
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Actual key read, digest computation, and verification of that digest
at index zero, with the original proof slice. The digest helper receives
the memory left by loading the key pointer. -/
def Signed (s : Sevm) (b : Devm) (signer group : Nat) (ptr len : B256) : Prop :=
  ∃ row p result gas t tail digest, row.getStor = b.getStor ∧
    RowRead s row (Nat.toB256 signer) p keySpace ∧
    SFunc.Run prog s (St row (Nat.toB256 group :: Nat.toB256 signer :: t :: tail)
      (keyPtr row p).2 gas) t_0a5c_c73 (.returned result) ∧
    result.getStor = row.getStor ∧ result.stack = digest :: tail ∧
    Verified s result result.memory (keyPtr row p).1.toB256 digest (Nat.toB256 0) ptr len

theorem Signed.transport {s : Sevm} {b d : Devm} {z g : Nat} {ptr len : B256}
    (h : Signed s b z g ptr len) (eq : d.getStor = b.getStor) : Signed s d z g ptr len := by
  obtain ⟨r,p,u,gas,t,tail,v,st,rest⟩ := h
  exact ⟨r,p,u,gas,t,tail,v,st.trans eq.symm,rest⟩

theorem beforeWrites {s : Sevm} {b d : Devm} {M : Mem} {G : Nat}
    {a l ptr t : B256} {S : List B256} (space : Space M entrySpace)
    (fork : CoveredFork s.benvStat.fork)
    (hg : (cdw s 36) < 2^64) (hs : (cdw s 4) < 2^128)
    (run : SFunc.Run prog s (St b (a :: l :: ptr :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: S) M G)
      t_1177_c59 (.returned d)) :
    (cdw s 4) / 2^64 ≠ (cdw s 36) ∧
    Manager s b (Nat.toB256 (cdw s 4)) ∧ Signed s b (cdw s 4) (cdw s 36) ptr l ∧
    ∃ b' g, b'.getStor = b.getStor ∧ b'.logs = b.logs ∧ Space b'.memory managerSpace ∧
      SFunc.RunCut prog s [] (St b' (a :: l :: ptr :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: S)
        b'.memory g) t_1202_c59 (.done (.returned d)) := by
  have p := run.cut
  ow at p
  obtain ⟨b1,Y,_,h1,len,⟨_,mgr⟩,st1,p⟩ := capture (k := 90) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obr p with different
  constructor
  · onorm at different
    simp only [Nat.and_comm 340282366920938463463374607431768211455,
      Nat.and_comm 18446744073709551615, and128, and_64, Nat.reducePow] at different hg hs ⊢
    omega
  ow at p
  obtain ⟨b2,Y,_,h2,len,⟨_,read⟩,st2,p⟩ := capture (k := 75) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨rowPtr,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨b3,Y,_,h3,len,⟨_,hash⟩,st3,p⟩ := capture (k := 73) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons rfl .nil))) p
  change Y.length = 1 at len
  obtain ⟨digest,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨b4,Y,g,h4,len,⟨_,verify⟩,st4,p⟩ := capture (k := 92) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨issuer,free⟩ := manager_check (n := 320+(320+(320+keySpace))) hs
    (space.weaken (by decide)) fork mgr
  obtain ⟨f,room⟩ := free
  obtain ⟨_,_,_,frame,_⟩ := rowLookup fork room hs read
  obtain ⟨_,ready,_⟩ := digest_bytes (n := 192+(abiSpace+managerSpace)) fork (by
    have wf := frame.room.wf
    exact ⟨by mem_disch,frame.room.free,frame.room.low,frame.room.high⟩) hs hg hash
  obtain ⟨verified,left⟩ := verifier_binding (n := managerSpace) ready fork verify
  have first := Edit.silentCall (k := 90) (by decide) rfl mgr
  have second := Edit.silentCall (k := 75) (by decide) rfl read
  have third := Edit.silentCall (k := 73) (by decide) rfl hash
  have fourth := Edit.silentCall (k := 92) (by decide) rfl verify
  refine ⟨issuer,?_,b4,g,h4.trans (h3.trans (h2.trans h1)),
    fourth.trans (third.trans (second.trans first)),left,p⟩
  exact ⟨b2,rowPtr,b3,_,_,_,digest,h2.trans h1,⟨_,_,_,_,_,read,st2,⟨f,room⟩⟩,hash,h3,st3,verified⟩

end Blanc.Lift.FlatSafeOwner
