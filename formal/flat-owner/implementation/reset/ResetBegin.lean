import FlatV.ResetCopy
import FlatV.EditRegister

/-! `_begin(next, oldRoot, prior, authority, acceptance)` (entry 187) up to its call of
`_install` (136): the plan hash, `_era`, `_planHash`, the successor profile's admission era,
the events Reset(era, hash) and Configured(profile, true), and `_root(next)`. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `keccak256(abi.encode(next))`. -/
def planHash (s : Sevm) :=
  Hk (be 32 (cdw s 36) ++ be 32 (cdw s 68) ++ be 32 (cdw s 100) ++ be 32 (cdw s 132))

/-- Insert `v` into the low `bits` bits of `x` with the compiler's mask of the high bits
(as configure's `Config.packLow`, for edit's `put`). -/
theorem packLow {x v bits mask : Nat}
    (hx : x < 2^256) (hv : v < 2^bits) (h : bits ≤ 256)
    (clr : mask = (2^(256-bits)-1)*2^bits) :
    (Nat.toB256 v ||| Nat.toB256 (mask &&& x)) = Nat.toB256 (put 0 bits x v) := by
  have above : x / 2^bits < 2^(256-bits) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.pow_sub_mul_pow _ h]
    exact hx
  have word := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have old : mask &&& x < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right hx
  apply B256.toNat_inj
  rw [B256.toNat_or,toNat_toB256',toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt word,
    Nat.mod_eq_of_lt old,Nat.mod_eq_of_lt (put_lt hx hv (by omega : 0+bits ≤ 256)),
    clr,Nat.and_comm,and_mask,Nat.mod_eq_of_lt above,Nat.or_comm,Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hv]
  simp only [put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero]

theorem clear64 : 115792089237316195423570985008687907853269984665640564039439137263839420088320 =
    (2^(256-64)-1)*2^64 := by decide

/-- Slots 0 and 1 after `_era = next.era` and `_planHash = hash`. -/
def beginBase (s : Sevm) (w : Nat → Nat) (j : Nat) :=
  if j % 2^256 = 1 then planHash s
  else if j % 2^256 = 0 then put 0 64 (w 0) (cdw s 36) else w j

/-- Storage after `_begin`'s writes: the successor profile's admission era follows the two
slot writes. This describes the actual order even if effective storage slots alias. -/
def beginWords (s : Sevm) (w : Nat → Nat) (j : Nat) :=
  let k := mapSlot (cdw s 100) 5
  let w' := beginBase s w
  if j % 2^256 = k % 2^256 then put 0 64 (w' k) (cdw s 36) else w' j

/-- `Reset(era, planHash)` and `Configured(profile, true)`. -/
def beginEvents (s : Sevm) : List Log :=
  [⟨s.currentTarget,[Nat.toB256 0xd7dbb31a1df452c1fdd44be0ec191629e7a6085e517f6752003b02e3be28d639,
      Nat.toB256 (cdw s 36),Nat.toB256 (planHash s)],[]⟩,
   ⟨s.currentTarget,[Nat.toB256 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7,
      Nat.toB256 (cdw s 100)],(Nat.toB256 1).toBytes⟩]

/-- The successor's root key: its profile and material, no scope, rights 3 (MANAGE|SIGN). -/
def rootFields (s : Sevm) (j : Nat) :=
  if j = 0 then cdw s 100 else if j = 32 then cdw s 132 else if j = 160 then 3 else 0

theorem rootWidths : Edit.Widths (rootFields s) :=
  ⟨by simp [rootFields], by simp [rootFields], by simp [rootFields], by simp [rootFields]⟩

theorem rootBounds (s : Sevm) (j : Nat) : rootFields s j < 2^256 := by
  unfold rootFields
  split_ifs
  · exact cdw_lt _ _
  · exact cdw_lt _ _
  · decide
  · decide

def beginSpace : Nat := 544 + installSpace

theorem beginRun {f n acc auth prior old P : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (beginSpace+n)) (plan : PlanAt M P s) (lo : 128 ≤ P) (hP : P + 128 ≤ f)
    (he : cdw s 36 < 2^64) (hr : cdw s 68 < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 acc :: Nat.toB256 auth :: Nat.toB256 prior ::
      Nat.toB256 old :: Nat.toB256 P :: tag :: S) M G) t_1abd_c187 (.returned d)) :
    ∃ c u m g fe, sto c s.currentTarget = beginWords s (sto b s.currentTarget) ∧
      c.logs = b.logs ++ beginEvents s ∧ (∀ z, c.getCode z = b.getCode z) ∧
      Edit.Installed s c u (cdw s 68) (rootFields s) old prior auth acc ∧
      d = St u S m g ∧ Room m fe n ∧ f ≤ fe ∧ fe ≤ f + beginSpace ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,flo,hi⟩ := room
  unfold beginSpace installSpace advanceSpace at hi
  have pe := plan.era
  have pr := plan.row
  have pp := plan.profile
  have pm := plan.material
  unfold mword at pe pr pp pm
  have p := run.cut
  ow at p
  onorm at p
  freeptr fp at p
  mnorm [pe, pr, pp, pm] at p
  rw [mask64, Nat.mod_eq_of_lt he, mask128, Nat.mod_eq_of_lt hr] at p
  have size : 2^256 + (160+f) - f + (2^256 - 32) = 2^256 + 2^256 + 128 := by omega
  simp only [Nat.reducePow] at size
  rw [size] at p
  okec at p
  onorm at p
  simp (disch := mem_disch) only [List.set,Nat.add_comm 160 f,Nat.add_comm 32 f,Nat.add_comm 64 f,
    read_extend,read_write_word,read_write_disj,read128,Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at p
  rw [← planHash] at p
  ow at p
  onorm at p
  mnorm [pe, pr, pp, pm] at p
  rw [mask64, Nat.mod_eq_of_lt he, packLow (sto_lt ..) he (by decide) clear64] at p
  ow at p
  rw [Nat.add_comm 64 P, pp] at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch] at p
  rw [packLow (sto_lt ..) he (by decide) clear64] at p
  mnorm [pe, pr, pp, pm] at p
  rw [Nat.add_comm 32 P, pr, mask64, Nat.mod_eq_of_lt he] at p
  simp only [List.set] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  rw [Nat.add_comm 64 P, Nat.add_comm 96 P] at p
  simp only [pp, pm] at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 136) (by decide) rfl p
  obtain ⟨u,m6,g6,fe6,rfl,inst,r6,l6,u6,k6⟩ := installRun (n := n) (f := f+544) fork
    (by refine ⟨by mem_disch,?_,by omega,by unfold installSpace advanceSpace; omega⟩
        mem_simp
        done)
    hr (by omega) (by omega)
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold mword <;> mem_simp <;> simp [rootFields])
    rootWidths (rootBounds s) e
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,m6,gas,fe6,?_,?_,?_,inst,rfl,r6,by omega,by unfold beginSpace; omega,?_⟩
  · have one : 1 % 2^256 = 1 := by decide
    have h1 : sto (afterSstore s (afterSstore s (afterSload s b (Nat.toB256 0)) (Nat.toB256 0)
        (Nat.toB256 (put 0 64 (sto b s.currentTarget 0) (cdw s 36)))) (Nat.toB256 1) (Nat.toB256 (planHash s)))
        s.currentTarget = beginBase s (sto b s.currentTarget) := by
      funext j
      simp only [beginBase,sto_afterSload,sto_afterSstore,Nat.zero_mod,one,planHash,Nat.mod_eq_of_lt (Hk_lt _),
        Nat.mod_eq_of_lt (put_lt (sto_lt ..) he (by decide : 0+64 ≤ 256))]
    have hb : ∀ k, beginBase s (sto b s.currentTarget) k < 2^256 := by
      intro k
      unfold beginBase planHash
      split_ifs
      · exact Hk_lt _
      · exact put_lt (sto_lt ..) he (by decide)
      · exact sto_lt ..
    funext j
    simp only [sto_addLog]
    rw [sto_afterSstore,sto_afterSload,h1,Nat.mod_eq_of_lt (put_lt (hb _) he (by decide))]
    rfl
  · simp only [Devm.addLog_logs,afterSstore_logs,afterSload_logs,List.append_assoc,beginEvents]
    rfl
  · intro z
    simp only [Devm.addLog_getCode,afterSstore_getCode,afterSload_getCode]
  · intro i lo hi
    rw [k6 i lo (by omega)]
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
