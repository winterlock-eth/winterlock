import FlatV.ConfigArgs

/-! The selector dispatch of `configure`, its argument decoder (entry 106) and the
call into the function body (entry 107). -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The five head words: signer, the profile's start (36), the canonical flag, the
start of `Signed` (its offset fits in 64 bits) and the survivor. -/
theorem decode
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3d4a_c106 (.returned d)) :
    ∃ g,
      d = St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (configSigned s) :: Nat.toB256 (cdw s 228) ::
        Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: S) M g ∧
      cdw s 4 < 2^128 ∧ cdw s 228 < 2 ∧ cdw s 260 < 2^64 ∧ cdw s 292 < 2^128 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := cfgEnter (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a2,p⟩ := cfgEnter (k := 161) (by decide) rfl p
  onorm at a2
  obtain ⟨_,rfl⟩ := structSix a2
  ow at p
  obtain ⟨_,_,a3,p⟩ := cfgEnter (k := 162) (by decide) rfl p
  onorm at a3
  obtain ⟨_,rfl,h2⟩ := argBool a3
  ow at p
  obr p with off
  ow at p
  obtain ⟨_,_,st,p⟩ := cfgEnter (k := 166) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structTwo st
  ow at p
  obtain ⟨_,_,a4,p⟩ := cfgEnter (k := 160) (by decide) rfl p
  onorm at a4
  obtain ⟨_,rfl,h4⟩ := arg128 a4
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  have bound := cdw_lt s 260
  onorm at off hd
  simp only [Nat.reducePow] at bound off h1 h2 h4
  have h3 : cdw s 260 < 2^64 := by
    simp only [Nat.reducePow]
    omega
  cases hd
  refine ⟨_,St.congrStack ?_,h1,h2,h3,h4⟩
  simp only [List.set, configSigned]

theorem dispatch (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (_fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.state = b.state ∧ d.state = raw.state ∧ b'.logs = b.logs ∧ d.logs = raw.logs ∧
      cdw s 4 < 2^128 ∧ cdw s 228 < 2 ∧ cdw s 260 < 2^64 ∧ cdw s 292 < 2^128 ∧
      Room M 128 entrySpace ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 292) ::
        Nat.toB256 (configSigned s) :: Nat.toB256 (cdw s 228) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0467_c107 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [selector,Nat.reducePow] at hc sel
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
  obtain ⟨_,_,dec,p⟩ := cfgEnter (k := 106) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,h3,h4⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := cfgEnter (k := 107) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,h1,h2,h3,h4,?_,main⟩
  refine ⟨by mem_disch,?_,by decide,by decide⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Config
