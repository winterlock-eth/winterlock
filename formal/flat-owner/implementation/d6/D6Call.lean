import FlatV.D6Lift
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u d : Devm} {M : Mem} {G : Nat} {S : List B256} {tag : B256}

private theorem nonzero (fp finalPtr : B256)
    (out : (((M.write fp.toNat (Nat.toB256 0).toBytes).read finalPtr.toNat
      (Nat.toB256 32 + fp - finalPtr).toNat).1 = toU8 (be 32 1))) : False := by
  have length := congrArg List.length out
  simp only [Mem.read,Array.sliceD_eq_map,List.length_map,List.length_range,
    show (toU8 (be 32 1)).length = 32 from rfl] at length
  rw [length] at out
  have equal : finalPtr.toNat = fp.toNat := by
    have := B256.toNat_lt finalPtr
    have := B256.toNat_lt fp
    rw [← toB256_toNat fp,← toB256_toNat finalPtr] at length
    onorm at length
    omega
  rw [equal] at out
  have word := (Blanc.Lift.Mem.memWord_write_word M fp.toNat (Nat.toB256 0)).1
  unfold memWord at word
  rw [out] at word
  exact (by decide : (toU8 (be 32 1)).toB256 ≠ Nat.toB256 0) word

theorem yes (p : SFunc.RunCut prog s [] u t_004b_c22 (.done (.halted d)))
    (out : d.output = toU8 (be 32 1)) : Good u := by
  cases hs : u.stack with
  | nil =>
    rw [St.self hs (rfl : u.memory = u.memory)] at p
    obtain ⟨_,p⟩ := ric_dest p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_push step
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_mload step
    obtain ⟨_,step,_⟩ := ric_next p
    have fail := of_run_swap step
    cases fail
  | cons x xs =>
    refine ⟨x,xs,hs,?_⟩
    rintro rfl
    rw [St.self hs (rfl : u.memory = u.memory)] at p
    ow at p
    obtain ⟨_,eq,answer,_⟩ := ric_return p
    cases eq
    rw [answer] at out
    simp only [read_snd,read_extend] at out
    exact nonzero _ _ out

private theorem signedLT {x y : B256}
    (hr : Ninst.Run s (St b (x :: y :: S) M G) (.reg .slt) d) :
    ∃ G', d = St b (B256.sltCheck x y :: S) M G' := by
  rcases of_run_reg hr with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  exact St.of_diff (v := B256.sltCheck) (Devm.diffBurn_of_applyBinary run)

/-- The decoder tests the signed length against 32. This yields an
upper bound as well, so rounding up for the free pointer cannot wrap. -/
private theorem decodeReturn {n f : Nat} (bound : n < 2^256) (small : f < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: Nat.toB256 (n+f) :: tag :: S) M G)
      t_04bf_c19 (.returned d)) :
    ∃ gas, d = St b (mword M f :: S) (M.read f 32).2 gas ∧ 32 ≤ n ∧ n < 2^255 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := signedLT step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  have cmp := B256.sltCheck_eq_zero (eqCheck_ne_zero enough)
  rw [B256.slt_iff (by decide)] at cmp
  simp only [B256.toNat_sub,Nat.lo,toNat_toB256'] at cmp
  onorm at eq
  simp only [Nat.reducePow] at bound small
  cases eq
  refine ⟨_,rfl,?_⟩
  change ¬ (2 ^ 255 ≤ _ ∨ _ < 32) at cmp
  omega

variable {last : Nat} {dep root sig v w a b1 c e g h i j dep' : B256}
private theorem returned {x : B256} (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (x :: root :: v :: w :: a :: b1 :: c :: e :: g ::
      h :: i :: j :: dep' :: tag :: S) M G) t_01ef_c7 (.done (.returned d))) : x = root := by
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  simp only [List.set] at eq
  cases eq
  exact eqCheck_ne_zero (ok.ne (St.stack ..))

theorem called (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256) (lo : 256 ≤ last) (hi : last < 2^256)
    (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 last :: sig :: dep :: root :: v :: w :: a ::
      b1 :: c :: e :: g :: h :: i :: j :: dep' :: tag :: S) M G) t_01b0_c7 (.done (.returned d))) :
    ∃ out, StaticAnswered s b dep.toAdr (M.read 256 (last-256)).1 out ∧
      32 ≤ out.length ∧ out.take 32 = root.toBytes := by
  ow at p
  onorm at p
  unfold mword at fp
  rw [fp] at p
  onorm at p
  ocall p with u flag out post size answered code
  ow at p
  obr p with enough
  have result := answered (post.flag.resolve_left (eqCheck_eq_zero (eqCheck_ne_zero enough)))
  ow at p
  obtain ⟨_,⟨_,r,q⟩|⟨_,_,fail⟩⟩ := ric_call (k := 19) rfl p
  swap
  · cases fail
  onorm at result r
  mem_simp at r result
  simp only [fp,post.returnData] at r
  onorm at r
  have length : (2^256+last-256) % 2^256 = last-256 := by
    rw [Nat.add_sub_assoc lo, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.reducePow] at length
  simp only [List.set,length,Nat.add_comm 256 out.length] at r
  rw [length] at result
  obtain ⟨_,rfl,minLen,_⟩ := decodeReturn size (by decide : (256:Nat) < 2^256) r
  have eq := returned ok q
  unfold mword at eq
  have n : (out.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left minLen]
  mem_simp at eq
  refine ⟨out,result,minLen,?_⟩
  rw [← eq,Bytes.toBytes_toB256_of_length n]

end Blanc.Lift.D6Profile
