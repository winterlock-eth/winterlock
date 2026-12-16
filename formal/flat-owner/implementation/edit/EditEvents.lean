import FlatV.EditCalls
import FlatV.EditPack

/-! The two events of `_install`: `Installed(stamp, prior, context, authority, acceptance,
block.timestamp)` and `Written(row, stamp, key)`, with the key encoder (entry 170). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

def installedLog (s : Sevm) (stamp prior context authority acceptance : B256) : Log :=
  ⟨s.currentTarget,
    [Nat.toB256 0x8307d5eb0a0c1bf370ebd46de58967623e068a3d5defa9c96b987f3c425d5485,stamp,prior],
    context.toBytes ++ (authority.toBytes ++ (acceptance.toBytes ++ s.benvStat.time.toBytes))⟩

theorem opening {context authority acceptance time : B256} (wf : Mem.Wf M) :
    (((((M.write f context.toBytes).write (f+32) authority.toBytes).write (f+64)
      acceptance.toBytes).write (f+96) time.toBytes).read f 128).1 =
      context.toBytes ++ (authority.toBytes ++ (acceptance.toBytes ++ time.toBytes)) := by
  have word {m : Mem} {i : Nat} {w : B256} (h : Mem.Wf m) :
      ((m.write i w.toBytes).read i 32).1 = w.toBytes :=
    read_write_self h (B256.length_toBytes _).symm
  simp (disch := mem_disch) only [read128,word,read_write_disj]

/-- The row topic is `uint128(row)`; callers pass rows below `2^128`. -/
def writtenLog (s : Sevm) (target stamp : B256) (payload : Bytes) : Log :=
  ⟨s.currentTarget,
    [Nat.toB256 0x5f8773c792bf5a134cb253293bd454bb4757afea3728aa474a9648be0ebe0f11,
      target,stamp],payload⟩

/-- The ABI encoding of a `Key` in memory (entry 170, returning through entry 11). -/
theorem eventKey {ptr : Nat} {fields : Nat → Nat} (wf : Mem.Wf M) (_lower : 128 ≤ ptr) (outside : ptr + 192 ≤ f)
    (high : f + 192 < 2^256) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: Nat.toB256 ptr :: tag :: S) M G)
      t_46f4_c170 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ (m.read f 192).1 = toU8 (fieldBytes fields) ∧
      Mem.Wf m ∧ (∀ i, i + 32 ≤ f → mword m i = mword M i) := by
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp only [List.set] at eq
  cases eq
  obtain ⟨id,material,account,first,depth,mask⟩ := key
  unfold mword at id material account first depth mask
  refine ⟨_,_,rfl,?_,by mem_disch,?_⟩
  · simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,id,material,account,first,depth,mask]
    obtain ⟨acct,firstFits,depthFits,maskFits⟩ := fits
    onorm
    simp (disch := mem_disch) only [read_192,read_extend,read_write_word,read_write_disj,
      fieldBytes,toU8_append,List.append_assoc]
  · intro i hi
    unfold mword
    mem_simp

theorem logPair {x y : Log} {stack : List B256} :
    (St ((b.addLog x).addLog y) stack M G).logs = b.logs ++ [x,y] := by
  change (b.logs ++ [x]) ++ [y] = _
  rw [List.append_assoc]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.eventKey
