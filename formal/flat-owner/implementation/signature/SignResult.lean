import FlatV.SignQuery
import FlatV.SignVerify

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u d : Devm} {M : Mem} {G i f idx : Nat} {tag : B256} {S : List B256}

def signedDigest (s : Sevm) (b : Devm) :=
  approvalDigest s (words s b) (asked s) (voteNonce s)

def Accepted (s : Sevm) (b : Devm) (idx : Nat) : Prop :=
  let r := voter s b
  let p := evmProfile s b r.id
  Gate s b r.id ∧ ∃ after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p r.material (signedDigest s b) idx r.height (signature s)) (toU8 (be 32 1))

theorem widths (s : Sevm) (b : Devm) :
    (voter s b).height < 256 ∧ (voter s b).start < 2^64 ∧ (voter s b).id < 2^256 := by
  simp only [voter,lookupData]
  split_ifs
  · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),sto_lt ..⟩
  all_goals exact ⟨by decide,by decide,by decide⟩

theorem checked (fork : CoveredFork s.benvStat.fork) (env : Envelope s b)
    (same : u.getStor = b.getStor) (outside : f+192 ≤ i) (frame : RowFrame M i 98000 (voter s b))
    (vote : VoteAt s M f (asked s) (voteNonce s)) (bound : idx < 2^64)
    (p : SFunc.RunCut prog s [] (St u (Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_28f4_c51 (.done (.returned d))) :
    Space d.memory 32 ∧ Accepted s b idx := by
  obtain ⟨height,_,id⟩ := widths s b
  obtain ⟨space,⟨adm,ret⟩,after,st,obs,yes⟩ := verify fork outside frame vote env.row env.kind height id bound p
  have stor : sto u s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  have prof : evmProfile s u (voter s b).id = evmProfile s b (voter s b).id := by
    unfold evmProfile words
    rw [stor]
  have hp := env.ptr
  have hl := env.limit
  have ptr : proofPtr s < 2^256 := by unfold proofPtr start; split <;> omega
  rw [prof] at obs yes
  rw [stor] at adm ret yes
  rw [toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt ptr,
    Nat.mod_eq_of_lt (by omega : proofLen s < 2^256)] at yes
  exact ⟨space,⟨adm,ret⟩,after,st.trans same,obs,yes⟩

end Blanc.Lift.FlatSafeOwner.Sign
