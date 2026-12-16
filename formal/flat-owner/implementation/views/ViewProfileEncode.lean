import FlatV.ViewHeadEncode
import FlatV.LiveActive
import FlatV.ProfileMemory

/-! `profileOf(bytes32)`'s callees: entry 98 (a blank `Profile` at the free
pointer, then `_profile(id)`, entry 130) and the `Profile` encoder (entry 99,
tail 11). -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
open Flat.Storage (Profile)
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The `Profile` encoder (entry 99): the six words of the profile at `p`
below `fe`, both addresses masked to 160 bits, the flag normalised. -/
theorem encodeProfile {p fe L : Nat} {q : Profile} (fork : CoveredFork s.benvStat.fork)
    (at_ : ProfileAt M p q) (below : p + 192 ≤ fe) (hLb : L ≤ 2^32) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 fe) (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L)
    (hf : fe + 192 ≤ L) (fin : fe ≤ M.size) (room : S.length ≤ 1000)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 fe :: Nat.toB256 p :: tag :: S) M G) t_402d_c99
      (WOut L M S G fe 192 400 [q.adapter % 2^160, q.runtime, q.dependency % 2^160, q.dependencyRuntime,
        q.parameters, if q.oneTime then 1 else 0]) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨plo, phi, had, hrt, hdp, hdr, hpa, hot, _, _⟩ := at_
  have kp : ∀ j, j + 32 ≤ fe → mword M j = mword M j := fun _ _ => rfl
  unfold t_402d_c99
  fpay 44
  fwalk 9
  rd (p)
  rw [had]
  fwalk 2
  wr (fe)
  vkeep
  have W : WordsAt Mw fe [q.adapter % 2^160] := ⟨vk.trans (by vmask), trivial⟩
  fpay 31
  fwalk 3
  rd (p + 32)
  rw [(kp (p + 32) (by omega)).trans hrt]
  fwalk 3
  wr (fe + 32)
  vkeep
  vput W q.runtime vk
  fpay 37
  fwalk 4
  rd (p + 64)
  rw [(kp (p + 64) (by omega)).trans hdp]
  fwalk 4
  wr (fe + 64)
  vkeep
  vput W (q.dependency % 2^160) (vk.trans (by vmask))
  fpay 31
  fwalk 3
  rd (p + 96)
  rw [(kp (p + 96) (by omega)).trans hdr]
  fwalk 3
  wr (fe + 96)
  vkeep
  vput W q.dependencyRuntime vk
  fpay 31
  fwalk 3
  rd (p + 128)
  rw [(kp (p + 128) (by omega)).trans hpa]
  fwalk 3
  wr (fe + 128)
  vkeep
  vput W q.parameters vk
  fpay 37
  fwalk 3
  rd (p + 160)
  rw [(kp (p + 160) (by omega)).trans hot]
  fwalk 5
  wr (fe + 160)
  vput W (if q.oneTime then 1 else 0) (vk.trans (boolWordCanon q.oneTime))
  fpay 41
  fwalk 2
  refine Reaches.jump (g := t_0a22_c11) rfl ?_
  unfold t_0a22_c11
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, wf, al, by omega, hM, fp, W, by omega⟩

/-- A return of a profile pointer `p` whose six words are `q`: state kept,
memory `After`, the free pointer `fe` at least 192 bytes above `p` and inside memory. -/
abbrev ProfRet (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (B : Devm) (q : Profile) (o : Outcome) : Prop :=
  ∃ b' p m g fe, o = .returned (St b' (Nat.toB256 p :: S) m g) ∧ b'.state = B.state ∧ After L M m ∧
    ProfileAt m p q ∧ mword m 64 = Nat.toB256 fe ∧ p + 192 ≤ fe ∧ fe ≤ m.size ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem ProfRet.ret {L c : Nat} {S : List B256} {B : Devm} {q : Profile} (o : Outcome)
    (h : ProfRet L c M S G B q o) : ∃ D, o = .returned D :=
  let ⟨_, _, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- Entry 98: a zeroed `Profile` at the free pointer `f` (the return
variable), then `_profile(id)`; the result is `profileWord`. -/
theorem profileBlank_fwd {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 960 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 16000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_0a6f_c98
      (ProfRet L 16000 M S G b (profileWord (sto b s.currentTarget) id)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_0a6f_c98
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 18
  fwalk 3
  wr (f)
  fpay 25
  fwalk 5
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 25
  fwalk 5
  wr (f + 96)
  fpay 25
  fwalk 5
  wr (f + 128)
  fpay 28
  fwalk 6
  wr (f + 160)
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 130) (g := t_1d1e_c130) rfl
    (profileAny_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega))
    Ret1.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, m1', g1', sa1, room1, _, at1, eq1⟩ :=
    profileRun (n := 0) fork hid ⟨wf, fp, by omega, by omega⟩ run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  have hm := St.memory_inj eq1
  have hs := (St.state_inj eq1).trans sa1
  subst hx hm
  have sp := profileSpace_le id
  have cm1 := calc_mono af1.cap
  have fr1 : mword m1 64 = Nat.toB256 (f + 192 + profileSpace id) := room1.free
  have fin1 : f + 192 + profileSpace id ≤ m1.size := by
    have := af1.fin
    rw [fr1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  try unfold t_0a22_c11
  fpay 29
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, _, rfl, hs, af1.trans (by omega) (Nat.le_refl _), at1, fr1,
    by omega, fin1, by omega⟩

end Blanc.Lift.FlatSafeOwner.Views
