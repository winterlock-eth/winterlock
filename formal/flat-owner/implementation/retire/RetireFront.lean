import FlatV.RetireBody

/-! The selector dispatch of `retireGroup(uint128,uint64,(uint64,bytes),uint128)`, its
argument decoding and the call into the function body (entry 93). -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Memory the body may use. Generous: the body's helpers need well under a megabyte. -/
def entrySpace := 2^20

def retireSelector : Nat := 0x5fb551ea

/-- The head slot of the retired group in the era of the pre-state. -/
def slotOf (s : Sevm) (b : Devm) := headKey s b (cdw s 36)

/-- The state effect of a successful `retireGroup` and its argument bounds. -/
structure Retired (s : Sevm) (b d : Devm) : Prop where
  signer : cdw s 4 < 2^128
  group : cdw s 36 < 2^64
  survivor : cdw s 100 < 2^128
  separate : cdw s 4 / 2^64 ≠ cdw s 36
  writes : Effect s b d (slotOf s b)
  /-- Accounts that had code keep it (the member's genesis key lives in its code). -/
  code : ∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x

theorem dispatch {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b) (_fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = retireSelector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.state = b.state ∧ d.state = raw.state ∧ b'.logs = b.logs ∧ d.logs = raw.logs ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^64 ∧ cdw s 100 < 2^128 ∧
      Room M 128 entrySpace ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 100) :: Nat.toB256 (signedPos s) ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0d47_c93 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [retireSelector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨bad,_,p⟩
    all_goals try (onorm at bad; omega)
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := enter (k := 92) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,h3,h4⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := enter (k := 93) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,h1,h2,h3,h4,?_,main⟩
  refine ⟨by mem_disch,?_,by decide,by decide⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner
