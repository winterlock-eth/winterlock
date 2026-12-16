import FlatV.SignBody
import FlatV.SignMagic

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3600000

/-- Both ABI entry points call the same validator. The legacy call checks the caller's Safe
version and hashes exactly its 66 decoded bytes before entering the validator. Neither branch
assumes canonical offsets for the dynamic calldata slices. -/
theorem dispatch {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = 0x1626ba7e ∨ cdw s 0 / 2^224 = 0x20c13b0b)
    (run : Exec 0 s b (.ok d)) :
    ∃ base g M t rest raw,
      base.getStor = b.getStor ∧ CodeKept b base ∧ (∀ n, 128+n < 2^256 → Room M 128 n) ∧
      SFunc.Run prog s (St base (sliceLen s 36 :: slicePtr s 36 :: Nat.toB256 (asked s) ::
        t :: rest) M g) t_149c_c126 (.returned raw) ∧
      pos s < 2^65 ∧ size s < 2^64 ∧ pos s + size s ≤ s.data.length ∧
      (cdw s 0 / 2^224 = 0x20c13b0b →
        (sliceLen s 4).toNat = 66 ∧ (slicePtr s 4).toNat + 66 ≤ s.data.length ∧ From14 s b) ∧
      (Space raw.memory 32 → d.output = magic s) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 2
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
    · onorm at bad
      omega
  ow at p
  rcases ric_branch p with ⟨high,_,p⟩ | ⟨low,_,p⟩
  · onorm at high
    have legacy : cdw s 0 / 2^224 = 0x20c13b0b := by omega
    have notDirect : cdw s 0 / 2^224 ≠ 0x1626ba7e := by omega
    iterate 2
      ow at p
      obrto p with other
      swap
      · onorm at other
        omega
    ow at p
    obrto p with mine
    · onorm at mine
      omega
    ow at p
    obtain ⟨_,_,dec,p⟩ := call (k := 110) (by decide) rfl p
    onorm at dec
    obtain ⟨_,rfl,envelope,payload⟩ := legacy_args dec
    obtain ⟨hp,hs,span⟩ := envelope_bounds envelope
    ow at p
    obtain ⟨_,_,main,p⟩ := call (k := 111) (by decide) rfl p
    obtain ⟨len,gate,u,gas,m,t,rest,raw,same,kept,init,guard,_,rfl⟩ := legacy_body fork (by
      intro n bound
      refine ⟨by mem_disch,?_,by decide,bound⟩
      mem_simp) main
    rw [asked,ite_eq_right notDirect]
    refine ⟨u,gas,m,t,rest,raw,same,kept,init,guard,hp,hs,span,fun _ => ⟨len,?_,gate⟩,
      fun space => emit_magic space p⟩
    rw [← len]
    exact payload.span
  onorm at low
  have direct : cdw s 0 / 2^224 = 0x1626ba7e := by omega
  iterate 2
    ow at p
    obrto p with other
    swap
    · onorm at other
      omega
  ow at p
  obrto p with mine
  · onorm at mine
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 114) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,envelope⟩ := digest_args dec
  obtain ⟨hp,hs,span⟩ := envelope_bounds envelope
  ow at p
  obtain ⟨_,_,main,p⟩ := call (k := 115) (by decide) rfl p
  obtain ⟨gas,t,rest,raw,guard,_,rfl⟩ := digest_body fork main
  rw [asked,ite_eq_left direct]
  refine ⟨_,gas,_,t,rest,raw,rfl,CodeKept.refl b,?_,guard,hp,hs,span,by intro; omega,
    fun space => emit_magic space p⟩
  intro n bound
  refine ⟨by mem_disch,?_,by decide,bound⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Sign
