import FlatV.EditDate
import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MemoryKey Widths installedLog writtenLog fieldBytes logPair opening keepsKey)
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}

def rowEvents := tailAt 306 t_05da_c19

private theorem eventKey {ptr tag : B256}
    (room : Room M f 15000)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: ptr :: tag :: S) M G)
      t_0b48_c24 (.returned d)) :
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
private theorem afterDate {stamp context hp acceptance authority prior ptr target h : B256}
    (room : Room M f 15000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 64 :: Nat.toB256 32 :: stamp :: context :: hp :: acceptance :: authority :: prior :: Nat.toB256 0 :: ptr ::
      target :: h :: S) M G) (tailAt 26 t_0776_c19) (.done (.returned d))) :
    d.getStor = b.getStor ∧ d.stack = S ∧ Space d.memory 15000 ∧
    ∃ payload, d.logs = b.logs ++
      [installedLog s stamp prior context authority acceptance,writtenLog s target stamp payload] ∧
      ∀ {i fields}, ptr = Nat.toB256 i → i+192 ≤ f → MemoryKey M i fields → Widths fields →
        payload = toU8 (fieldBytes fields) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  obtain ⟨_,_,run,p⟩ := call (k := 24) (by decide) rfl p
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

private theorem dated {stamp : Nat} {tag : B256}
    (fork : CoveredFork s.benvStat.fork)
    (room : Room M f 15160)
    (run : SFunc.Run prog s (St b (s.benvStat.number.toB256 :: Nat.toB256 stamp ::
      Nat.toB256 0 :: tag :: S) M G) t_09ab_c23 (.returned d)) :
    let root := Edit.dateHash 0 stamp s.benvStat.number
    root ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 root :: S) m gas ∧
      Room m (f+160) 15000 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  okec at p
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  have length : Nat.toB256 (2^256+(2^256+(f+160)-f)%2^256-32) = Nat.toB256 128 := by
    rw [show 2^256+(2^256+(f+160)-f)%2^256-32 = 2^256 + 128 by omega, ← toB256_mod]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,toB256_mod]
  simp only [Nat.reducePow] at length
  simp only [length,List.set,Nat.add_comm 32 f,
    Nat.add_comm 160 f] at p
  simp (disch := mem_disch) only [read128,read_extend,read_write_disj,read_write_word,
    toB256_toU8_be,toNat_toB256',Nat.reducePow,Nat.reduceMod,
    Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at p
  obr p with nz
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  simp only [List.set] at eq
  cases eq
  refine ⟨?_,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · onorm at nz
    unfold Edit.dateHash
    omega
  · mem_simp
  intro i l u
  unfold mword
  mem_simp


/-- The extra mapping entry records the dated genesis link. Its write
precedes both logs and is the only storage change in this suffix. -/
theorem eventRoom {q k context hp acceptance authority prior h : B256}
    {stamp target ptr : Nat} {fields : Nat → Nat}
    (fork : CoveredFork s.benvStat.fork)
    (room : Room M f 15160) (size : target < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (p : SFunc.RunCut prog s [] (St b (q :: k :: Nat.toB256 stamp :: context :: hp ::
      acceptance :: authority :: prior :: Nat.toB256 0 :: Nat.toB256 ptr ::
      Nat.toB256 target :: h :: S) M G) rowEvents (.done (.returned d))) :
    Edit.DateWrite s b d target stamp 0 ∧ d.stack = S ∧ Space d.memory 15000 ∧ d.logs = b.logs ++
      [installedLog s (Nat.toB256 stamp) prior context authority acceptance,
       writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,_,run,p⟩ := call (k := 23) (by decide) rfl p
  obtain ⟨nz,m,_,rfl,⟨wf,fp,lower,hi⟩,keep⟩ := dated fork room run
  ow at p
  okec at p
  walk 4 at p
  onorm at p
  simp only [scratch,List.set] at p
  obtain ⟨same,stk,left,payload,events,bytes⟩ := afterDate (f := f+160) (by
    refine ⟨by mem_disch,?_,lower,hi⟩
    mem_simp
    exact fp) p
  have emitted := bytes (i:=ptr) (fields:=fields) rfl (by omega)
    ((key.transport keep lo outside).transport (f := f) (by
      intro i l u
      unfold mword
      mem_simp) lo outside) fits
  rw [emitted,afterSstore_logs] at events
  refine ⟨⟨?_,nz,?_⟩,stk,left,events⟩
  · rw [sto_of_stor (congrFun same),sto_afterSstore,and128,Nat.mod_eq_of_lt size,ite_eq_left rfl,
      Nat.mod_eq_of_lt (show Edit.dateHash 0 stamp s.benvStat.number < 2^256 from Hk_lt _)]
  · intro j sep
    rw [sto_of_stor (congrFun same),sto_afterSstore,and128,Nat.mod_eq_of_lt size,ite_eq_right sep]

end Blanc.Lift.Init.Member
