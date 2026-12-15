import FlatV.UpdateAdvanceTail
import FlatV.UpdateAdvanceEncode

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b before : Devm} {M : Mem} {f pad G start slot ptr dest : Nat}
    {tag : B256} {S : List B256}

private theorem advanceCall {c e dig fmt : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M (f+96) 0) (size : M.size = f+96+pad)
    (hi : f≤78000) (af : (f+pad)%32=0) (small : pad<32)
    (outside : ptr+192 ≤ f)
    (code : ∀ i, b.getCode i=before.getCode i)
    (count : sto b s.currentTarget (slot+1)/2^64%2^64+1 < 2^64)
    (stack : S.length ≤ 36) (gas : 90000 ≤ G) (spent : start ≤ G+30000) :
    Reaches prog s (St b (Nat.toB256 13853 :: Nat.toB256 (f+128) :: Nat.toB256 ptr ::
      Nat.toB256 dest :: c :: e :: dig :: fmt :: Nat.toB256 7300 :: Nat.toB256 slot ::
      Nat.toB256 f :: Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M (G+8))
      (.callNext 140 t_1c84_c97) (AdvancedTo before start f pad S) := by
  obtain ⟨_,⟨m,g,left,sz,rm,rfl⟩,enc⟩ := encodeHeadForAdvance (b := b) (s := s) (G := G)
    (ptr := ptr) (tag := Nat.toB256 7300) (d := Nat.toB256 dest)
    (c := c) (e := e) (dig := dig) (fmt := fmt)
    (S := Nat.toB256 slot :: Nat.toB256 f :: Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S)
    room size (by omega) (by omega) small (by omega) (by wroom) (by omega)
  fby rx_callRet rfl enc
  exact advanceTail fork write sz rm hi af small code count stack (by omega) (by omega)

theorem advanceRead (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M (f+96) 0) (size : M.size = f+96+pad)
    (hi : f≤78000) (af : (f+pad)%32=0) (small : pad<32)
    (ht : dest < 2^128) (outside : ptr+192 ≤ f)
    (count : countAt dest (words s b) < 2^64)
    (stack : S.length ≤ 36) (gas : 107000 ≤ G) (spent : start ≤ G+13000) :
    Reaches prog s (St b (Nat.toB256 32 :: Nat.toB256 0 :: Nat.toB256 f :: Nat.toB256 64 ::
      Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M G) (tailAt 26 t_1bf0_c97)
      (AdvancedTo b start f pad S) := by
  obtain ⟨wf,fp,lo,_⟩ := room
  have shift := fork.rules_shifts
  have al : (f+96+pad)%32=0 := by omega
  fpay 10
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 5
  rowScratch 0 capAt (f+96+pad) alignAt al
  fwalk 2
  rowScratch 32 capAt (f+96+pad) alignAt al
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := f+96+pad) (c := 42) rfl rfl
    (by rowSize) al (by omega) rfl rfl (by wroom)
  fwalk 6
  rowScratch 0 capAt (f+96+pad) alignAt al
  fwalk 1
  rowScratch 32 capAt (f+96+pad) alignAt al
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := f+96+pad) (c := 42) rfl rfl
    (by rowSize) al (by omega) rfl rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 1
  fby rx_mloadN (i' := 64) (v := Nat.toB256 (f+96)) (n := f+96+pad)
    rfl (by rowSize) al (by omega) (by mem_simp; exact fp) (by wroom)
  fwalk 28
  have group : dest / 2^64 % 2^64 = dest / 2^64 := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.reducePow] at group
  onorm
  simp only [scratch,mask64,List.set,Nat.reducePow,group]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  refine advanceCall fork write ?_ (by rowSize) hi af small outside ?_ ?_ stack (by omega) (by omega)
  · refine ⟨by mem_disch,?_,lo,by omega⟩
    mem_simp
    exact fp
  · intro j
    simp only [code_load]
  · simp only [sto_afterSload]
    exact count

end Blanc.Lift.FlatSafeOwner.Live.Update
