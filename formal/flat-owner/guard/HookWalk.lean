import FlatV.HookPart

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b d : Devm} {M : Mem} {G base len i cursor last nonce : Nat}
    {tag : B256} {S : List B256} {bs : Bytes}

theorem wordAt (span : base+bs.length ≤ s.data.length)
    (bytes : bs = (s.data.drop base).take bs.length) (ok : i+32 ≤ bs.length) :
    Bundle.wordAt bs i = cdw s (base+i) := by
  unfold Bundle.wordAt cdw
  rw [List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega),bytes,
    List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop,
    List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]

private theorem first (span : base+bs.length ≤ s.data.length)
    (bytes : bs = (s.data.drop base).take bs.length) (ok : i < bs.length)
    (mode : cdw s (base+i) / 2^248 = 0) : bs[i]? = some 0 := by
  have one : s.data.sliceD (base+i) 1 0 = [bs[i]] := by
    have copy : (bs.drop i).take 1 = s.data.sliceD (base+i) 1 0 := by
      rw [bytes,List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop,
        List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]
    rw [← copy,List.drop_eq_getElem_cons ok]
    rfl
  have tail := Bytes.toNat_lt (s.data.sliceD (base+i+1) 31 0)
  rw [sliceD_length] at tail
  unfold cdw at mode
  rw [show (32:Nat) = 1+31 by rfl,slice_split,one,toNat_append,toNat_singleton,sliceD_length] at mode
  rw [List.getElem?_eq_getElem ok]
  congr 1
  apply UInt8.toNat_inj.mp
  change bs[i].toNat = 0
  omega

def Saw (s : Sevm) (before after : Devm) (mem : Mem) (nonce base lengthLimit : Nat) (x : Bundle.Part) :=
  x.owner < 2^160 ∧ x.offset+32+x.envelope.length ≤ lengthLimit ∧
  x.envelope = (s.data.drop (base+(x.offset+32))).take x.envelope.length ∧
  Invoked s before after mem nonce x.owner (base+(x.offset+32)) x.envelope.length

private theorem dynamic {u : Devm} (span : base+bs.length ≤ s.data.length)
    (bytes : bs = (s.data.drop base).take bs.length)
    (bound : cursor+32+cdw s (base+cursor) ≤ bs.length)
    (addr : cdw s (base+i) < 2^160)
    (ran : Invoked s b u M nonce (cdw s (base+i)) (base+(cursor+32)) (cdw s (base+cursor))) :
    Saw s b u M nonce base bs.length ⟨cdw s (base+i),cursor,Bundle.payload bs cursor⟩ := by
  have word := wordAt span bytes (i:=cursor) (by omega)
  have size : (Bundle.payload bs cursor).length = cdw s (base+cursor) := by
    rw [Bundle.payload,word,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  simp only [Saw,size]
  refine ⟨addr,bound,?_,ran⟩
  rw [Bundle.payload,word,bytes,List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop]

/-- A caller can thread a storage and memory invariant through the
actual entry and return frames of each _count call. -/
def Step (s : Sevm) (nonce base len last : Nat) (inv : Nat → Devm → Mem → Prop) (fact : Bundle.Part → Prop) :=
  ∀ {remaining b u m} {x : Bundle.Part}, inv (remaining+1) b m →
    (∃ i, i + 65*(remaining+1) = last ∧ x.owner = cdw s (base+i)) → Saw s b u m nonce base len x →
    inv remaining u u.memory ∧ fact x

variable {inv : Nat → Devm → Mem → Prop} {fact : Bundle.Part → Prop}

/-- Every successful backedge consumes one 65-byte header and one
contiguous length-prefixed envelope, preserving the underlying stack. -/
theorem walkParts (fork : CoveredFork s.benvStat.fork)
    (small : bs.length < 2^64) (bound : base < 2^66)
    (span : base+bs.length ≤ s.data.length) (bytes : bs = (s.data.drop base).take bs.length)
    (remaining : Nat) (step : Step s nonce base bs.length last inv fact) (initial : inv remaining b M)
    (limit : i+65*remaining = last) (width : cursor ≤ bs.length)
    (fixed : last ≤ bs.length)
    (p : SFunc.RunCut prog s [] (St b (headers i cursor last nonce bs.length base tag S)
      M G) t_0736_c42 (.done (.returned d))) :
    ∃ xs, Bundle.guardParts bs remaining i cursor = some xs ∧ ∀ x ∈ xs, fact x := by
  induction remaining generalizing i cursor b M G with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at limit
    unfold headers at p
    ow at p
    obr p with done
    · onorm at done
      omega
    ow at p
    obr p with same
    onorm at same
    have eq : cursor = bs.length := by omega
    exact ⟨[],by rw [Bundle.guardParts,ite_eq_left eq],by simp⟩
  | succ n ih =>
    unfold headers at p
    ow at p
    obr p with done
    swap
    · onorm at done
      omega
    obtain ⟨fit,addr,mode,off,_,p⟩ := header (i:=i) small bound (by omega) (by omega) p
    obtain ⟨size,u,ran,g,p⟩ := part fork small bound width p
    obtain ⟨next,called⟩ := step initial ⟨i,limit,rfl⟩ (dynamic span bytes size addr ran)
    obtain ⟨tail,rest,all⟩ := ih (i:=i+65) next (by omega) size p
    have v := first span bytes (i:=i+64) (by omega) mode
    have owner := wordAt span bytes (i:=i) (by omega)
    have offset := wordAt span bytes (i:=i+32) (by omega)
    have len := wordAt span bytes (i:=cursor) (by omega)
    refine ⟨⟨cdw s (base+i),cursor,Bundle.payload bs cursor⟩ :: tail,?_,?_⟩
    · rw [Bundle.guardParts,owner,offset,len,ite_eq_left ⟨fit,addr,v,off,size⟩,rest]
      rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact called
    exact all x old

theorem fromLoop {threshold : Nat} (fork : CoveredFork s.benvStat.fork)
    (small : len < 2^64) (bound : base < 2^66)
    (span : base+len ≤ s.data.length) (fixed : 65*threshold ≤ len)
    (step : Step s nonce base len (65*threshold) inv fact) (initial : inv threshold b M)
    (p : SFunc.RunCut prog s [] (St b (headers 0 (65*threshold) (65*threshold) nonce len base tag S)
      M G) t_0736_c53 (.done (.returned d))) :
    let bundle := s.data.sliceD base len 0
    ∃ xs, Bundle.guardParts bundle threshold 0 (65*threshold) = some xs ∧
      Bundle.safeParts bundle (65*threshold) threshold 0 = some xs ∧
      xs.length = threshold ∧ Bundle.packed len (65*threshold) xs ∧ ∀ x ∈ xs, fact x := by
  let bs := s.data.sliceD base len 0
  have n : bs.length = len := sliceD_length ..
  have bytes : bs = (s.data.drop base).take bs.length := by
    rw [n]
    unfold bs
    rw [List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]
  rw [← n] at p fixed span small step
  obtain ⟨xs,parsed,called⟩ := walkParts fork small bound span bytes threshold step initial
    (i:=0) (by omega) fixed fixed p
  obtain ⟨safe,size,exactLen⟩ := Bundle.same_parts le_rfl parsed
  rw [n] at exactLen
  exact ⟨xs,parsed,safe,size,exactLen,called⟩

end Blanc.Lift.FlatTransactionGuard.Hook
