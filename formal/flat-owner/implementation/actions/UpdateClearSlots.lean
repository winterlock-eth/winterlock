import FlatV.UpdateWriteManager
import FlatV.UpdateEntry
import FlatV.LiveCommitManager

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag hp blank issuer : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem other {k j : Nat} (v : B256) (sep : j % 2^256 ≠ k % 2^256) :
    words s (afterSstore s b (Nat.toB256 k) v) j = words s b j := by
  rw [← toB256_toNat v]
  simp only [words,sto_afterSstore,ite_eq_right sep]

private theorem extra {k j : Nat} (v : B256) (sep : j % 2^256 ≠ k % 2^256) :
    words s (afterSstore s (afterSload s b (Nat.toB256 k)) (Nat.toB256 k) v) j = words s b j := by
  rw [other v sep]
  simp only [words,sto_afterSload]

theorem clearSlots (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f managerSpace) (lo : f ≤ M.size) (al : M.size%32=0)
    (ht : cdw s 36 < 2^128) (stack : S.length≤2) (gas : 145000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g,
      (∀ j, OutsideRow (cdw s 36) j → words s u j = words s b j) →
      (∀ a, u.getCode a=b.getCode a) → Room m f managerSpace → m.size=M.size → G≤g+145000 →
      Reaches prog s (St u (Nat.toB256 64 :: 0 :: Nat.toB256 (cdw s 36) :: blank :: 0 ::
        issuer :: (args s ++ tag :: S)) m g) (tailAt 61 t_0ec9_c15) P) :
    Reaches prog s (St b (hp :: blank :: 0 :: issuer :: (args s ++ tag :: S)) M G) t_0ec9_c15 P := by
  have push := fork.rules_push0
  have low := room.low
  have enough : 96 ≤ M.size := by omega
  obtain ⟨sz,mem,_⟩ := scratchFrame (u:=Nat.toB256 (cdw s 36)) (v:=Nat.toB256 3) room enough
  simp only [args,List.cons_append,List.nil_append]
  fpay 150
  fwalk 5
  rw [show Nat.toB256 (cdw s 36) &&& Bytes.toB256 [255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255] = Nat.toB256 (cdw s 36) by
    change Nat.toB256 (cdw s 36) &&& Nat.toB256 (2^128-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : cdw s 36 < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt ht]]
  fwalk 3
  scratch0 al, enough
  fwalk 4
  scratch32 al, enough
  fwalk 3
  scratchK al, enough, (cdw s 36), 3
  fwalk 2
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 50
  fwalk 5
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 5
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 30
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  -- The compiler reuses the row key in scratch and switches the base to slot 7.
  let scratch := (M.write 0 (Nat.toB256 (cdw s 36)).toBytes).write 32 (Nat.toB256 3).toBytes
  let next := scratch.write 32 (Nat.toB256 7).toBytes
  have nextSize : next.size = M.size := by
    unfold next
    rw [scratchSize (by unfold scratch; omega),sz]
  have digest : Bytes.keccak (next.read 0 64).1 = Nat.toB256 (mapSlot (cdw s 36) 7) := by
    have wf := room.wf
    unfold next scratch
    rw [keccak_eq]
    mem_simp
    rw [← toU8_append,kec_toU8,mapSlot]
  have space : Room next f managerSpace := by
    have wf := mem.wf
    refine ⟨by unfold next; exact wf.write ..,?_,mem.low,mem.high⟩
    unfold next
    rw [read_write_disj wf (by mem_disch)]
    exact mem.free
  fpay 80
  fwalk 2
  fby rx_mstoreN (i':=32) (c:=3) rfl sz
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 2
  fby rx_keccakN (i':=0) (sz':=64) (c:=42) (v:=Nat.toB256 (mapSlot (cdw s 36) 7))
    rfl rfl nextSize al (by omega) rfl digest (by wroom)
  fwalk 2
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine tail _ _ _ ?_ ?_ space nextSize (by omega)
  · intro j sep
    obtain ⟨sep,root⟩ := sep
    rw [other _ root,show Nat.toB256 (mapSlot (cdw s 36) 3) + Bytes.toB256 [1] =
          Nat.toB256 (mapSlot (cdw s 36) 3+1) from add_eq _ 1,
      show Nat.toB256 (mapSlot (cdw s 36) 3) + Bytes.toB256 [2] =
          Nat.toB256 (mapSlot (cdw s 36) 3+2) from add_eq _ 2,
      show Nat.toB256 (mapSlot (cdw s 36) 3) + Bytes.toB256 [3] =
          Nat.toB256 (mapSlot (cdw s 36) 3+3) from add_eq _ 3,
      show Nat.toB256 (mapSlot (cdw s 36) 3) + Bytes.toB256 [4] =
          Nat.toB256 (mapSlot (cdw s 36) 3+4) from add_eq _ 4,
      extra _ (sep 4 (by decide)),other _ (sep 3 (by decide)),extra _ (sep 2 (by decide)),
      other _ (sep 1 (by decide)),other _ (k:=mapSlot (cdw s 36) 3) (sep 0 (by decide))]
  · intro a
    simp only [code_store,code_load]

end Blanc.Lift.FlatSafeOwner.Live.Update
