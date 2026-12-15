import FlatV.EditCalls
import FlatV.EditPack

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}

/-- Solidity event selectors for Installed(bytes32,bytes32,bytes32,bytes32,bytes32,uint256)
and Written(uint128,bytes32,(bytes32,bytes32,address,uint64,uint8,uint8)).
Each executes at the current storage address, including under DELEGATECALL. -/
def installedLog (s : Sevm) (stamp prior context authority acceptance : B256) : Log :=
  ⟨s.currentTarget,
    [Nat.toB256 0x8307d5eb0a0c1bf370ebd46de58967623e068a3d5defa9c96b987f3c425d5485,stamp,prior],
    context.toBytes ++ (authority.toBytes ++ (acceptance.toBytes ++ s.benvStat.number.toB256.toBytes))⟩

def writtenLog (s : Sevm) (target stamp : B256) (payload : Bytes) : Log :=
  ⟨s.currentTarget,
    [Nat.toB256 0x5f8773c792bf5a134cb253293bd454bb4757afea3728aa474a9648be0ebe0f11,
      Nat.toB256 (2^128-1) &&& target,stamp],payload⟩

private theorem eventKey {ptr tag : B256}
    (room : Room M f managerSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: ptr :: tag :: S) M G)
      t_33a2_c124 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f managerSpace ∧
      ∀ {i fields}, ptr = Nat.toB256 i → i+192 ≤ f → MemoryKey M i fields → Widths fields →
        (m.read f 192).1 = toU8 (fieldBytes fields) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold managerSpace at hi
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  intro i fields addr before key fits
  subst ptr
  obtain ⟨id,material,account,first,depth,mask⟩ := key
  unfold mword at id material account first depth mask
  onorm
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,id,material,account,first,depth,mask]
  obtain ⟨acct,firstFits,depthFits,maskFits⟩ := fits
  onorm
  simp (disch := mem_disch) only [read_192,read_extend,read_write_word,read_write_disj,
    fieldBytes,toU8_append,List.append_assoc]

theorem logPair {x y : Log} {stack : List B256} :
    (St ((b.addLog x).addLog y) stack M G).logs = b.logs ++ [x,y] := by
  change (b.logs ++ [x]) ++ [y] = _
  rw [List.append_assoc]
  rfl

def afterDate := tailAt 22 t_22bb_c143

theorem opening {context authority acceptance height : B256} (wf : Mem.Wf M) :
    (((((M.write f context.toBytes).write (f+32) authority.toBytes).write (f+64)
      acceptance.toBytes).write (f+96) height.toBytes).read f 128).1 =
      context.toBytes ++ (authority.toBytes ++ (acceptance.toBytes ++ height.toBytes)) := by
  have word {m : Mem} {i : Nat} {w : B256} (h : Mem.Wf m) :
      ((m.write i w.toBytes).read i 32).1 = w.toBytes :=
    read_write_self h (B256.length_toBytes _).symm
  simp (disch := mem_disch) only [read128,word,read_write_disj]

theorem keepsKey {context authority acceptance height : B256} (wf : Mem.Wf M)
    {i fields l n} (before : i+192 ≤ f) (words : MemoryKey M i fields) :
    MemoryKey ((((((((M.extend 64 32).write f context.toBytes).write (f+32) authority.toBytes).write (f+64)
      acceptance.toBytes).write (f+96) height.toBytes).extend 64 32).extend l n).extend 64 32) i fields := by
  obtain ⟨id,material,account,first,depth,mask⟩ := words
  unfold mword at id material account first depth mask
  constructor <;> unfold mword <;>
    simp (disch := mem_disch) only [read_extend,read_write_disj,id,material,account,first,depth,mask]

/-- The suffix of the compiled row writer executes exactly two LOG3s.
The opening is determined by the stack. The payload of the second log
is the ABI key when the source tuple is below the allocation pointer. -/
theorem eventLogs {stamp context hp acceptance authority prior oldRoot ptr target h j : B256}
    (room : Room M f managerSpace)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 64 :: Nat.toB256 32 :: stamp :: context :: hp :: acceptance :: authority :: prior :: oldRoot :: ptr ::
      target :: h :: j :: S) M G) afterDate (.done (.returned d))) : Space d.memory managerSpace ∧
    ∃ payload, d.logs = b.logs ++
      [installedLog s stamp prior context authority acceptance,writtenLog s target stamp payload] ∧
      ∀ {i fields}, ptr = Nat.toB256 i → i+192 ≤ f → MemoryKey M i fields → Widths fields →
        payload = toU8 (fieldBytes fields) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold managerSpace at hi
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  obtain ⟨_,_,run,p⟩ := call (k := 124) (by decide) rfl p
  obtain ⟨m,_,rfl,room,key⟩ := eventKey (f := f) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) run
  obtain ⟨wf1,fp1,_,_⟩ := room
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  constructor
  · rw [St.memory]
    refine ⟨f,by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp1
  refine ⟨(m.read f 192).1,?_,?_⟩
  · have l1 : (Nat.toB256 (128+f)-Nat.toB256 f).toNat = 128 := by
      rw [sub_eq,toNat_toB256']
      omega
    have l2 : (Nat.toB256 (f+192)-Nat.toB256 f).toNat = 192 := by
      rw [sub_eq,toNat_toB256']
      omega
    have clean : (Nat.toB256 f).toNat = f := by rw [toNat_toB256']; omega
    rw [logPair,show (Bytes.toB256 [64]).toNat = 64 by decide,fp1,l1,l2,clean,
      opening (wf.extend 64 32),read_snd,read_extend]
    rfl
  intro i fields addr before words fits
  refine key addr before ?_ fits
  exact keepsKey (context := context) (authority := authority) (acceptance := acceptance) (height := s.benvStat.number.toB256)
    wf before words

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.eventLogs
