import FlatV.InitRowKey

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MemoryKey Widths MetaAt WrittenFields)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {ptr q target G : Nat} {S : List B256}

private theorem locate {a head c t e h : B256} {stamp epoch : Nat} (fork : CoveredFork s.benvStat.fork)
    (bound : ptr+192 < 2^256) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ q) (low : 128 ≤ q) (size : target < 2^128)
    (room : Room M (q+128) 15160) (atQ : mword M q = Nat.toB256 ptr)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (epochBound : epoch < 2^64)
    (info : MetaAt M q stamp (sto b s.currentTarget 0 % 2^64) epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: Nat.toB256 stamp :: a :: head :: c :: t :: e :: Nat.toB256 0 ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: S) M G) (tailAt 59 t_05da_c19) (.done (.returned d))) :
    ∃ u, WrittenFields s b u (FlatSafeOwner.mapSlot target 3) fields stamp epoch ∧
      Edit.DateWrite s u d target stamp 0 ∧ d.stack = S ∧
      Space d.memory 15000 ∧ FullWords s b u (FlatSafeOwner.mapSlot target 3) fields epoch ∧
      d.logs = b.logs ++ registrationEvents s (Nat.toB256 stamp) a c t e (Nat.toB256 target) fields := by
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
  refine writeFields (ptr := ptr) fork size lower bound (by omega) ?_ fits bounds ?_ stampBound epochBound ?_ p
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

theorem installFields {y a c t e h : B256} {stamp hp epoch : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M q (128+15160)) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ q) (size : target < 2^128)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (stampBound : stamp < 2^256) (headLo : 128 ≤ hp) (headHi : hp+96 ≤ q)
    (headEpoch : mword M (hp+32) = Nat.toB256 epoch) (epochBound : epoch < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 stamp :: y :: a :: Nat.toB256 hp :: c :: t :: e :: Nat.toB256 0 ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: S) M G) t_05da_c19 (.done (.returned d))) :
    ∃ u, WrittenFields s b u (FlatSafeOwner.mapSlot target 3) fields stamp epoch ∧
      Edit.DateWrite s u d target stamp 0 ∧ d.stack = S ∧
      Space d.memory 15000 ∧ FullWords s b u (FlatSafeOwner.mapSlot target 3) fields epoch ∧
      d.logs = b.logs ++ registrationEvents s (Nat.toB256 stamp) a c t e (Nat.toB256 target) fields := by
  obtain ⟨wf,fp,low,high⟩ := room
  have hS := fork.shanghaiOnwards
  walk 5 at p
  onorm at p
  rw [fp] at p
  walk 54 at p
  onorm at p
  suffices done : ∃ u, WrittenFields s (afterSload s b (Nat.toB256 0)) u (FlatSafeOwner.mapSlot target 3) fields stamp epoch ∧
      Edit.DateWrite s u d target stamp 0 ∧
      d.stack = S ∧ Space d.memory 15000 ∧
      FullWords s (afterSload s b (Nat.toB256 0)) u (FlatSafeOwner.mapSlot target 3) fields epoch ∧
      d.logs = (afterSload s b (Nat.toB256 0)).logs ++ registrationEvents s (Nat.toB256 stamp) a c t e (Nat.toB256 target) fields by
    obtain ⟨u,w,date,stk,space,full,events⟩ := done
    rw [afterSload_logs] at events
    have raw : FullWords s b u (FlatSafeOwner.mapSlot target 3) fields epoch := by
      obtain ⟨mask,tag⟩ := full
      simp only [FlatSafeOwner.words,sto_afterSload] at mask tag
      exact ⟨mask,tag⟩
    refine ⟨u,⟨w.key,w.stamp,?_,w.epoch,?_⟩,date,stk,space,raw,events⟩
    · rw [w.era,sto_afterSload]
    intro i ne
    rw [w.other i ne,sto_afterSload]
  refine locate (ptr := ptr) fork (by omega) lo hi low size ?_ ?_ ?_ fits bounds stampBound epochBound ?_ p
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

end Blanc.Lift.Init.Member
