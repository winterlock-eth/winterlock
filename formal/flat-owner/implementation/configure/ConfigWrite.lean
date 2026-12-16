import FlatV.ConfigRetire

/-! `_keep(id, p)` (entry 118): a profile that is not built in is stored as six words at
`mapSlot id 4`; the two addresses keep the high 96 bits of their words and the one-time flag
the high 248 bits of its word. Storage keys wrap modulo the EVM word size. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def wrProfile (q : Profile) (slot : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % 2^256 = (slot+5) % 2^256 then put 0 8 (w (slot+5)) (if q.oneTime then 1 else 0)
  else if j % 2^256 = (slot+4) % 2^256 then q.parameters % 2^256
  else if j % 2^256 = (slot+3) % 2^256 then q.dependencyRuntime % 2^256
  else if j % 2^256 = (slot+2) % 2^256 then put 0 160 (w (slot+2)) q.dependency
  else if j % 2^256 = (slot+1) % 2^256 then q.runtime % 2^256
  else if j % 2^256 = slot % 2^256 then put 0 160 (w slot) q.adapter
  else w j

private theorem sameSlot (k i j : Nat) (a : i < 6) (b : j < 6) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

private theorem slotZero (k i : Nat) (a : i < 6) :
    (k+i) % 2^256 = k % 2^256 ↔ i = 0 := sameSlot k i 0 a (by decide)

/-- `_keep(id, p)`: built-in profiles are never stored. -/
def keep (q : Profile) (id : Nat) (w : Nat → Nat) : Nat → Nat :=
  if builtinCode id = 0 then wrProfile q (mapSlot id 4) w else w

theorem writeProfile {ptr id : Nat} {q : Profile} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 id :: tag :: S) M G) t_194f_c118
      (.returned d)) :
    ∃ u m g, d = St u S m g ∧ Scratch M m ∧ u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧
      sto u s.currentTarget = keep q id (sto b s.currentTarget) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨lower,_,a,r,dep,dr,params,one,ha,hd⟩ := at_
  unfold mword at a r dep dr params one
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun e
  clear e
  rw [Nat.mod_eq_of_lt hid] at p
  ow at p
  obrto p with h
  · ow at p
    onorm at p
    okec at p
    ow at p
    onorm at p
    have one' : (M.read (160 + ptr) 32).1.toB256 = Nat.toB256 (if q.oneTime = true then 1 else 0) := by
      rw [Nat.add_comm]
      exact one
    have key : kec (toU8 (be 32 id) ++ toU8 (be 32 4)) = mapSlot id 4 := by
      simp only [← toU8_append, kec_toU8, mapSlot]
    mnorm [a, r, dep, dr, params, one', key, mask160, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd, List.set] at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    have bc : builtinCode id = 0 := by
      have lt := builtinCode_lt id
      generalize builtinCode id = c at h lt ⊢
      rcases c with _ | _ | _ | _ | c
      · rfl
      all_goals first | exact absurd h (by decide) | omega
    have mask160 : 115792089237316195423570985007226406215939081747436879206741300988257197096960 =
        (2^(256-160)-1)*2^160 := by decide
    have maskByte : 115792089237316195423570985008687907853269984665640564039457584007913129639680 =
        (2^(256-8)-1)*2^8 := by decide
    have small : (if q.oneTime = true then 1 else 0) < 2^8 := by split <;> decide
    simp only [packLow (sto_lt ..) ha (by decide) mask160, packLow (sto_lt ..) hd (by decide) mask160,
      packLow (sto_lt ..) small (by decide) maskByte]
    refine ⟨_,_,_,rfl,⟨by mem_disch,fun i lo => by unfold mword; mem_simp⟩,?_,?_,?_⟩
    · simp only [afterSstore_logs, afterSload_logs]
    · intro x
      simp only [afterSstore_getCode, afterSload_getCode]
    · funext j
      simp (disch := decide) only [keep, bc, ↓reduceIte, wrProfile, sto_afterSstore, sto_afterSload,
        sameSlot, slotZero, Nat.reduceEqDiff, Nat.mod_eq_of_lt (put_lt (sto_lt ..) ha (by decide : 0+160 ≤ 256)),
        Nat.mod_eq_of_lt (put_lt (sto_lt ..) hd (by decide : 0+160 ≤ 256)),
        Nat.mod_eq_of_lt (put_lt (sto_lt ..) small (by decide : 0+8 ≤ 256))]
  · ow at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    have bc : builtinCode id ≠ 0 := by
      intro z
      rw [z] at h
      exact h (by decide)
    refine ⟨b,_,g,rfl,Scratch.refl wf,rfl,fun _ => rfl,?_⟩
    simp only [keep, bc, ↓reduceIte]

end Blanc.Lift.FlatSafeOwner.Config
