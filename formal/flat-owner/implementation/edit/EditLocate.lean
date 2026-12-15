import FlatV.EditKey

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {off ptr q target G : Nat} {S : List B256}

private theorem locate {a head c t e h j : B256} {stamp epoch oldRoot : Nat} (fork : CoveredFork s.benvStat.fork)
    (outside : ptr+192 ≤ q) (bound : ptr+192 < 2^256) (lower : 128 ≤ ptr) (low : 128 ≤ q) (size : target < 2^128)
    (room : Room M (q+128) (160+managerSpace)) (atQ : mword M q = Nat.toB256 ptr)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (epochBound : epoch < 2^64)
    (info : MetaAt M q stamp (sto b s.currentTarget 0 % 2^64) epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: Nat.toB256 stamp :: a :: head :: c :: t :: e :: Nat.toB256 oldRoot ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) (tailAt 47 t_20f0_c143) (.done (.returned d))) :
    DatedFields s b d target fields stamp epoch oldRoot ∧ Space d.memory managerSpace ∧
    d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) e a t c,
      writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  obtain ⟨wf,fp,lo,high⟩ := room
  ow at p
  okec at p
  walk 7 at p
  onorm at p
  have small : 340282366920938463463374607431768211455 &&& target = target := by
    rw [Nat.and_comm, and128, Nat.mod_eq_of_lt size]
  simp only [small,scratch] at p
  onorm at p
  simp only [small] at p
  mem_simp at p
  unfold mword at atQ
  rw [atQ] at p
  refine write (ptr := ptr) fork size lower (by omega) bound ?_ fits bounds ?_ stampBound epochBound ?_ p
  case refine_2 =>
    refine ⟨by mem_disch,?_,lo,high⟩
    mem_simp
    exact fp
  case refine_3 =>
    obtain ⟨a1,a2,a3⟩ := info
    constructor <;> unfold mword <;> mem_simp
    · exact a1
    · exact a2
    · exact a3
  refine key.transport (f := ptr+192) ?_ lower le_rfl
  intro i l u
  unfold mword
  mem_simp

/-- The runtime row writer used by both edit and reset commits the same
stamp to storage and both indexed topics. -/
theorem installLogged {y a c t e h j : B256} {stamp hp epoch oldRoot : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M q (288+managerSpace)) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ q) (size : target < 2^128)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (headLo : 128 ≤ hp) (headHi : hp+96 ≤ q)
    (headEpoch : mword M (hp+32) = Nat.toB256 epoch) (epochBound : epoch < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp :: c :: t :: e :: Nat.toB256 oldRoot ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) t_20f0_c143 (.done (.returned d))) :
    DatedFields s b d target fields stamp epoch oldRoot ∧ Space d.memory managerSpace ∧
    d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) e a t c,
      writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  obtain ⟨wf,fp,low,high⟩ := room
  have hS := fork.shanghaiOnwards
  walk 5 at p
  onorm at p
  rw [fp] at p
  walk 42 at p
  onorm at p
  suffices done : DatedFields s (afterSload s b (Nat.toB256 0)) d target fields stamp epoch oldRoot ∧
      Space d.memory managerSpace ∧
      d.logs = (afterSload s b (Nat.toB256 0)).logs ++ [installedLog s (Nat.toB256 stamp) e a t c,
        writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] by
    obtain ⟨⟨z,w,date⟩,space,logs⟩ := done
    refine ⟨⟨z,⟨w.key,w.stamp,?_,w.epoch,?_⟩,date⟩,space,by rw [afterSload_logs] at logs; exact logs⟩
    · rw [w.era,sto_afterSload]
    intro i ne
    rw [w.other i ne,sto_afterSload]
  refine locate (ptr := ptr) fork hi (by omega) lo low size ?_ ?_ ?_ fits bounds stampBound epochBound ?_ p
  · refine ⟨by mem_disch,?_,by omega,by omega⟩
    mem_simp
    rw [Nat.add_comm 128 q]
  · unfold mword
    mem_simp
  · refine key.transport ?_ lo hi
    intro i l u
    unfold mword
    mem_simp
  · have full (w : B256) : Bytes.toB256 (List.sliceD w.toBytes 0 32 0) = w := by
      rw [List.sliceD, List.drop_zero, List.takeD_eq_take _ (by rw [B256.length_toBytes]),
        List.take_of_length_le (by rw [B256.length_toBytes]), B256.toB256_toBytes]
    rw [sto_afterSload]
    rw [show 32+(32+(32+q)) = q+96 by omega,show 32+(32+q) = q+64 by omega]
    constructor <;> unfold mword <;> mem_simp
    · rw [show (Nat.toB256 256).bexp (Nat.toB256 0) = Nat.toB256 1 by decide +kernel]
      onorm
      rw [Nat.sub_self,full,mask64,mask64]
      congr 1
      omega
    · unfold mword at headEpoch
      rw [Nat.add_comm 32 hp,headEpoch]
      onorm
      rw [Nat.sub_self,full,mask64,Nat.mod_eq_of_lt epochBound]

theorem installFields {y a c t e h j : B256} {stamp hp epoch oldRoot : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M q (288+managerSpace)) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ q) (size : target < 2^128)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (headLo : 128 ≤ hp) (headHi : hp+96 ≤ q)
    (headEpoch : mword M (hp+32) = Nat.toB256 epoch) (epochBound : epoch < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp :: c :: t :: e :: Nat.toB256 oldRoot ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) t_20f0_c143 (.done (.returned d))) :
    DatedFields s b d target fields stamp epoch oldRoot ∧ Space d.memory managerSpace := by
  obtain ⟨stored,space,_⟩ := installLogged fork room lo hi size key fits bounds stampBound headLo headHi
    headEpoch epochBound p
  exact ⟨stored,space⟩

theorem install {y a c t e h j : B256} {stamp hp epoch oldRoot : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M q (288+managerSpace)) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ q) (size : target < 2^128)
    (key : KeyAt s M ptr off) (fits : Fits s off)
    (stampBound : stamp < 2^256) (headLo : 128 ≤ hp) (headHi : hp+96 ≤ q)
    (headEpoch : mword M (hp+32) = Nat.toB256 epoch) (epochBound : epoch < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp :: c :: t :: e :: Nat.toB256 oldRoot ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) t_20f0_c143 (.done (.returned d))) :
    DatedFields s b d target (keyWord s off) stamp epoch oldRoot ∧ Space d.memory managerSpace :=
  installFields fork room lo hi size key.generic fits.generic (fun _ => cdw_lt ..)
    stampBound headLo headHi headEpoch epochBound p

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.installLogged
