import FlatV.HookConfig
import FlatV.HookDecode

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector := 0x75f0bb52

def Reached (s : Sevm) (b : Devm) := ∃ after mem gas tail f, Room mem f (2^128+64) ∧
  SFunc.Run prog s (St b (Nat.toB256 (length s) :: Nat.toB256 (offset s) ::
    Nat.toB256 1142 :: tail) mem gas) t_05fc_c53 (.returned after)

private theorem caller {f : Nat} (room : Room M f (2^128+64))
    (run : SFunc.Run prog s (St b (tag :: Nat.toB256 (length s) ::
      Nat.toB256 (offset s) :: S) M G) t_03fd_c22 (.returned d)) :
    s.caller.toB256.toNat = account ∧ Reached s b := by
  have p := run.cut
  ow at p
  obr p with called
  ow at p
  obtain ⟨_,_,a,_⟩ := enter (k:=53) (by decide) rfl p
  have equal := congrArg B256.toNat (eqCheck_ne_zero called)
  onorm at equal
  exact ⟨equal.symm,_,_,_,_,f,room,a⟩

theorem entry
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    offset s < 2^66 ∧ length s < 2^64 ∧ offset s + length s ≤ s.data.length ∧
    s.caller.toB256.toNat = account ∧ Reached s b := by
  obtain ⟨f,hf,h⟩ := lifted image run
  rw [show prog[0]? = some t_0000_c0 from rfl] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have q := SFunc.Run.cut h
  simp only [selector,Nat.reducePow] at sel
  ow at q
  obr q with value
  ow at q
  obr q with len
  ow at q
  obr q with low
  swap
  · onorm at low
    omega
  ow at q
  obr q with high
  · onorm at high
    omega
  ow at q
  obrto q with matchSel
  · onorm at matchSel
    omega
  ow at q
  obtain ⟨_,u,a,q⟩ := enter (k:=21) (by decide) rfl q
  have init : Room (Mem.empty.write 64 (Nat.toB256 128).toBytes) 128 0 :=
    ⟨Mem.wf_empty.write ..,by rw [read_write_word Mem.wf_empty,toB256_toU8_be],by decide,by decide⟩
  obtain ⟨ptr,small,span,_,_,_,_,_,rfl,left⟩ := decoded init a
  ow at q
  obtain ⟨_,_,body,_⟩ := enter (k:=22) (by decide) rfl q
  exact ⟨ptr,small,span,caller left body⟩

end Blanc.Lift.FlatTransactionGuard.Hook
