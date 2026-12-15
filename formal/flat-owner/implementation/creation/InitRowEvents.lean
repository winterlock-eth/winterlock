import FlatV.EditEvents
import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MemoryKey Widths installedLog writtenLog fieldBytes logPair opening keepsKey)
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}

def rowEvents := tailAt 306 t_05d7_c19

private theorem eventKey {ptr tag : B256}
    (room : Room M f 15000)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: ptr :: tag :: S) M G)
      t_0aac_c26 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f 15000 ∧
      ∀ {i fields}, ptr = Nat.toB256 i → i+192 ≤ f → MemoryKey M i fields → Widths fields →
        (m.read f 192).1 = toU8 (fieldBytes fields) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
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
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,Nat.add_comm 160 i,id,material,account,first,depth,mask]
  obtain ⟨acct,firstFits,depthFits,maskFits⟩ := fits
  onorm
  have low {x n : Nat} (h : x < 2^n) : (2^n-1) &&& x = x := by
    rw [Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt h]
  have a := low acct
  have b := low firstFits
  have c := low depthFits
  simp only [Nat.reducePow,Nat.reduceSub] at a b c
  rw [a,b,c]
  simp (disch := mem_disch) only [read_192,read_extend,read_write_word,read_write_disj,
    fieldBytes,toU8_append,List.append_assoc]

/-- The suffix of the compiled row writer executes exactly two LOG3s.
The opening is determined by the stack. The payload of the second log
is the ABI key when the source tuple is below the allocation pointer. -/
theorem eventRoom {q k stamp context hp acceptance authority prior ptr target h : B256}
    (room : Room M f 15000)
    (p : SFunc.RunCut prog s [] (St b (q :: k :: stamp :: context :: hp :: acceptance :: authority :: prior :: ptr ::
      target :: h :: S) M G) rowEvents (.done (.returned d))) :
    d.getStor = b.getStor ∧ d.stack = S ∧ Space d.memory 15000 ∧
    ∃ payload, d.logs = b.logs ++
      [installedLog s stamp prior context authority acceptance,writtenLog s target stamp payload] ∧
      ∀ {i fields}, ptr = Nat.toB256 i → i+192 ≤ f → MemoryKey M i fields → Widths fields →
        payload = toU8 (fieldBytes fields) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  obtain ⟨_,_,run,p⟩ := call (k := 26) (by decide) rfl p
  obtain ⟨m,_,rfl,room,key⟩ := eventKey (f := f) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) run
  obtain ⟨wf1,fp1,_,_⟩ := room
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [St.memory]
    refine ⟨f,by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp1
  refine ⟨(m.read f 192).1,?_,?_⟩
  · have l1 : (Nat.toB256 (96+f)-Nat.toB256 f).toNat = 96 := by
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
  exact keepsKey (context := context) (authority := authority) (acceptance := acceptance)
    wf before words

end Blanc.Lift.Init.Member
