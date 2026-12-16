import FlatV.UpdateAction
import FlatV.UpdateEntryGrant
import FlatV.EditProof
import FlatV.EditEffect

/-! `edit` with valid inputs and enough gas succeeds: the body (entry 87)
from the decoded words to its return, and the whole call from PC zero. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Flat.Storage (builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {G : Nat}

set_option maxRecDepth 8192 in
/-- The body: the deadline and both rows (`opening`), `_allowed`, the grant's
verifier (`grant`), either branch and the survivor's check (`action`). -/
theorem body (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b) (g : Nat) (gas : 7300000 + 55000 ≤ g) :
    Reaches prog s (St b (args s ++ [Nat.toB256 0x0231, Nat.toB256 Edit.selector]) startMem g) t_108a_c87
      (Ret0 131072 7300000 startMem [Nat.toB256 Edit.selector] g) := by
  have sh := ok.shape
  have k1 : calculateMemoryGasCost 131072 ≤ 46000 := by decide
  have k2 : calculateMemoryGasCost 66848 ≤ 46000 := by decide
  have k3 : calculateMemoryGasCost 86848 ≤ 46000 := by decide
  have hsz := startSize
  have r0 := startRoom
  -- `omega` must not see `startMem.size` (comparing it with a numeral unfolds `startMem`).
  have hsz' : ∀ z, z = startMem.size → z = 96 := fun z h => h.trans hsz
  have grow0 : ∀ n, 96 ≤ n → startMem.size ≤ n := fun n h => hsz ▸ h
  have cs : calculateMemoryGasCost startMem.size = calculateMemoryGasCost 96 := by rw [hsz]
  have al0 : startMem.size % 32 = 0 := by simp only [hsz]
  have hM0 : startMem.size + 20000 ≤ 66848 := by rw [hsz]; decide
  have sz0 : 96 ≤ startMem.size := hsz ▸ Nat.le_refl 96
  have g0 : 60000 + calculateMemoryGasCost 66848 ≤ g + calculateMemoryGasCost startMem.size := by
    rw [cs]
    clear hsz cs al0 hM0 sz0
    omega
  refine opening (L := 66848) (f := 128) fork sh ok.genesis ok.now (by decide) r0.wf r0.free al0 (by decide)
    hM0 (by decide) (by decide) sz0 (by simp) g0 ?_
  clear al0 hM0 sz0 g0
  intro a m1 g1 x y fe f1 sa at1 hfe fp1 fin1 hf1 af1 hg1
  rw [cs] at hg1
  have gr1 := af1.grow
  rw [hsz] at gr1
  clear hsz cs
  have cm1 := calc_mono af1.cap
  have cap1 := af1.cap
  obtain ⟨g1', rfl⟩ : ∃ g', g1 = g' + 8 := ⟨g1 - 8, by omega⟩
  refine Reaches.callRet (j := 169) (g := t_230c_c169) rfl
    (allowed_fwd (a := a) (b := b) fork sh.signer sh.target at1 (by omega) af1.al (by have := af1.cap; omega)
      ok.allow (fun h => emptyFlag_ne h) ok.fields (by simp [args]) (by omega)) Kept0.ret fun D r _ => ?_
  obtain ⟨g2, e2, hg2⟩ := r
  cases e2
  have at1a : RowAt m1 128 fe x y (Edit.lookup s a 4) := by rw [Edit.lookup_state sa]; exact at1
  refine grant (b := a) (L := 86848) fork sh (ok.genesis.state sa) ok.fields
    (by rw [Edit.lookup_state sa]; exact gate_of_state ok.gate sa) (by rw [Edit.lookup_state sa]; exact ok.builtin)
    (by rw [Edit.lookup_state sa]; exact ok.height) ok.length ((extHash_state sa _).trans ok.pinned)
    (by rw [Edit.lookup_state sa, Edit.editHash_state sa]; exact ok.grant.same sa)
    at1a (by decide) hfe (by decide) af1.wf fp1 af1.al (by decide) (by have := af1.cap; omega) (by omega) fin1
    (by simp) (by omega) ?_
  intro a2 m2 g3 f3 st2 code2 at2 hfe2 fp2 fin2 af2 hg3
  have al2 : Edit.Alike a2 b := alike_of st2 code2 sa
  have at2b : RowAt m2 128 fe x y (Edit.lookup s b 4) := by rw [← Edit.lookup_state sa]; exact at2
  have cm2 := calc_mono af2.cap
  have cap2 := af2.cap
  have gr2 := af2.grow
  refine Reaches.mono (action (L := 131072) fork ok al2 at2b (by decide) hfe2 (by decide) af2.wf fp2 af2.al
    (by decide) (by have := af2.cap; omega) (by have := af2.cap; omega) fin2
    (by have := af2.grow; omega) (by simp) (by omega)) ?_
  rintro o ⟨b', m', g', rfl, af', hg'⟩
  refine ⟨b', m', g', rfl, af'.trans (grow0 _ (by have := af2.grow; omega)) (Nat.le_refl _), ?_⟩
  rw [hsz' _ rfl]
  omega

/-- A successful `edit` call from PC zero of the pinned implementation, and
every execution has that outcome. A deletion leaves the target blank and the
survivor elsewhere; an installation has `_install`'s full effect. In both
branches the grant's verifier accepted the edit statement. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector)
    (ok : Prepared s b) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Edit.Survivor s post ∧ Edit.Answer s b ∧
      (if cdw s 68 = 0 then (∃ o, Edit.Removed s b o post) ∧ Edit.lookup s post 36 = blank ∧
        cdw s 324 ≠ cdw s 36 else ∃ o, Edit.Applied s b o post) ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post, ⟨run⟩, unique⟩ := entry (c := 7300000) image fresh fork value sel ok.shape (by omega)
    fun g hg => body fork ok g (by omega)
  refine ⟨post, ⟨run⟩, Edit.edit_survivor image fresh fork sel run, (Edit.edit_grant image fresh fork sel run).2.2,
    ?_, unique⟩
  have eq : keyWord s 68 0 = cdw s 68 := rfl
  split
  · next z =>
    have z' : keyWord s 68 0 = 0 := by rw [eq]; exact z
    obtain ⟨bl, other, _⟩ := Edit.edit_delete_blank image fresh fork sel z' run
    exact ⟨Edit.edit_delete image fresh fork sel z' run, bl, other⟩
  · next z =>
    have nz : keyWord s 68 0 ≠ 0 := by rw [eq]; exact z
    exact Edit.edit_path image fresh fork sel nz run

end Blanc.Lift.FlatSafeOwner.Live.Update
