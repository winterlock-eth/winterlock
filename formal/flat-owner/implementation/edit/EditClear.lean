import FlatV.EditEvents
import FlatV.EditDigestEncoding
import FlatV.EditLive
import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

structure Cleared (s : Sevm) (b d : Devm) : Prop where
  blank : rowData (sto d s.currentTarget) (mapSlot (cdw s 36) 3) = FlatSafeOwner.blank
  date : sto d s.currentTarget (mapSlot (cdw s 36) 7) = 0
  other : ∀ j, OutsideRow s j → sto d s.currentTarget j = sto b s.currentTarget j
  optionsPadding : Apart s → let k := mapSlot (cdw s 36) 3
                   sto d s.currentTarget (k+2) / 2^240 = sto b s.currentTarget (k+2) / 2^240
  tagPadding : Apart s → let k := mapSlot (cdw s 36) 3
               sto d s.currentTarget (k+4) / 2^128 = sto b s.currentTarget (k+4) / 2^128

private theorem logPayload
    (room : Room M f managerSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: Nat.toB256 68 :: tag :: S) M G)
      t_3489_c99 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f managerSpace ∧
      (m.read f 192).1 = toU8 (editKeyBytes s) := by
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 141) (by decide) rfl p
  obtain ⟨_,_,rfl,r,_,_,encoded⟩ := encode_key (lenWord := 0) (pad := 0) (n := managerSpace-192) (f := f) room a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,_,rfl,r,encoded⟩

private theorem clearOptions (x : Nat) (hx : x < 2^256) :
    (115790322390251417039241401711187164934754157181743688420499462401711837020160 &&& x)
      % 2^256 = 2^240 * (x / 2^240) := by
  change (((2^16-1) * 2^240) &&& x) % 2^256 = _
  rw [Nat.and_comm, and_mask,Nat.mod_eq_of_lt (by omega : x / 2^240 < 2^16), Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem clearTags (x : Nat) (hx : x < 2^256) :
    (115792089237316195423570985008687907852929702298719625575994209400481361428480 &&& x)
      % 2^256 = 2^128 * (x / 2^128) := by
  change (((2^128-1) * 2^128) &&& x) % 2^256 = _
  rw [Nat.and_comm, and_mask,Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem sameSlot (k i j : Nat) (a : i < 5) (b : j < 5) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

private theorem slotZero (k i : Nat) (a : i < 5) :
    (k+i) % 2^256 = k % 2^256 ↔ i = 0 := sameSlot k i 0 a (by decide)

private theorem zeroSlot (k i : Nat) (a : i < 5) :
    k % 2^256 = (k+i) % 2^256 ↔ 0 = i := sameSlot k 0 i (by decide) a

def deletedLog (s : Sevm) : Log :=
  writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 0) (toU8 (editKeyBytes s))

private theorem ready {u : Devm} {x y : B256}
    (p : SFunc.RunCut prog s [] (St u (x :: y :: S) M G) t_1082_c17 (.done (.returned d)))
    (room : Space M managerSpace) (logs : u.logs = b.logs ++ [deletedLog s]) (cleared : Cleared s b u) :
    ∃ v gas a c, Cleared s b v ∧ v.logs = b.logs ++ [deletedLog s] ∧ Space v.memory managerSpace ∧
      SFunc.RunCut prog s [] (St v (a :: c :: S) v.memory gas)
        t_1082_c17 (.done (.returned d)) := by
  refine ⟨St u [] M 0,G,x,y,?_,logs,room,p⟩
  obtain ⟨h,date,j,k,l⟩ := cleared
  exact ⟨h,date,j,k,l⟩

private theorem historySlot (key : Nat) (wf : Mem.Wf M) :
    kec (((((M.write 0 (Nat.toB256 key).toBytes).write 32 (Nat.toB256 3).toBytes).extend 0 64).write 32
        (Nat.toB256 7).toBytes).read 0 64).1 = mapSlot key 7 := by
  mem_simp
  rw [← toU8_append,kec_toU8,mapSlot]

theorem clear {hp blankPtr empty issuer a b1 c e signer : B256}
    (fork : CoveredFork s.benvStat.fork) (ht : cdw s 36 < 2^128) (room : Room M f managerSpace)
    (p : SFunc.RunCut prog s [] (St b
      (hp :: blankPtr :: empty :: issuer :: Nat.toB256 (cdw s 324) :: a :: b1 :: c :: e ::
       Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) M G) t_0ec9_c15
      (.done (.returned d))) :
    ∃ u gas x y, Cleared s b u ∧ u.logs = b.logs ++ [deletedLog s] ∧ Space u.memory managerSpace ∧
      SFunc.RunCut prog s [] (St u
        (x :: y :: Nat.toB256 (cdw s 324) :: a :: b1 :: c :: e ::
         Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) u.memory gas)
        t_1082_c17 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  onorm at p
  simp only [scratch,and128] at p
  onorm at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [List.set,read_snd,historySlot _ wf] at p
  mem_simp at p
  rw [fp] at p
  obtain ⟨_,_,a1,p⟩ := call (k := 99) (by decide) rfl p
  obtain ⟨_,_,rfl,r,encoded⟩ := logPayload (f := f) ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩ a1
  obtain ⟨wf',fp',_,_⟩ := r
  ow at p
  onorm at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  refine ready p ?_ ?_ ?_
  · refine ⟨f,by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp'
  · unfold managerSpace at hi
    have length : (Nat.toB256 (f+192)-Nat.toB256 f).toNat = 192 := by
      rw [sub_eq,toNat_toB256']
      omega
    have clean : (Nat.toB256 f).toNat = f := by rw [toNat_toB256']; omega
    simp only [Devm.addLog_logs,afterSload_logs,afterSstore_logs,deletedLog,writtenLog,fp',length,
      clean,read_snd,read_extend,encoded]
    onorm
    rw [Nat.and_comm, and128, Nat.mod_eq_of_lt ht]
  have opts := clearOptions _ (sto_lt b s.currentTarget (mapSlot (cdw s 36) 3+2))
  have tags := clearTags _ (sto_lt b s.currentTarget (mapSlot (cdw s 36) 3+4))
  constructor
  case other =>
    intro j h
    simp only [sto_addLog,sto_afterSload,sto_afterSstore]
    obtain ⟨h,root⟩ := h
    rw [ite_eq_right root]
    have h0 := h 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [ite_eq_right (h 4 (by decide)),ite_eq_right (h 3 (by decide)),ite_eq_right (h 2 (by decide)),
      ite_eq_right (h 1 (by decide)),ite_eq_right h0]
  case date =>
    simp only [sto_addLog,sto_afterSstore,↓reduceIte,Nat.zero_mod]
  case optionsPadding =>
    intro apart
    have sep := apart 2 (by decide)
    simp (disch := decide) only [sto_addLog,sto_afterSload,sto_afterSstore,ite_eq_right sep,
      sameSlot,slotZero,Nat.reduceEqDiff,↓reduceIte,opts]
    omega
  case tagPadding =>
    intro apart
    have sep := apart 4 (by decide)
    simp (disch := decide) only [sto_addLog,sto_afterSload,sto_afterSstore,ite_eq_right sep,
      sameSlot,slotZero,Nat.reduceEqDiff,↓reduceIte,tags]
    omega
  case blank =>
    simp (disch := decide) only [rowData,blank,RowData.mk.injEq,sto_addLog,
      sto_afterSload,sto_afterSstore,sameSlot,slotZero,zeroSlot,Nat.reduceEqDiff,↓reduceIte,
      Nat.zero_mod,ite_self,opts,tags]
    split_ifs <;> simp only [true_and,Nat.zero_mod,Nat.zero_div,and_true] <;> omega

end Blanc.Lift.FlatSafeOwner.Edit
