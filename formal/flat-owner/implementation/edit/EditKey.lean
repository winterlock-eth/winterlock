import FlatV.Registration
import FlatV.EditFields
import FlatV.EditMetadata

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {ptr k G : Nat} {S : List B256}

def row (s : Sevm) (d : Devm) (k : Nat) : Flat.Storage.Words := fun i => sto d s.currentTarget (k+i)

structure StoredFields (s : Sevm) (d : Devm) (k : Nat) (fields : Nat → Nat) : Prop where
  id : profile.read (row s d k) = fields 0
  material : Flat.Storage.material.read (row s d k) = fields 32
  account : scope.read (row s d k) = fields 64
  first : start.read (row s d k) = fields 96
  depth : height.read (row s d k) = fields 128
  mask : rights.read (row s d k) = fields 160

abbrev Stored (s : Sevm) (d : Devm) (k off : Nat) := StoredFields s d k (keyWord s off)

/-- The complete five-word row, with the original era and a frame
for every slot outside the row even under modular slot arithmetic. -/
structure WrittenFields (s : Sevm) (b d : Devm) (k : Nat) (fields : Nat → Nat) (stampValue epochValue : Nat) : Prop where
  key : StoredFields s d k fields
  stamp : rowStamp.read (row s d k) = stampValue
  era : rowEra.read (row s d k) = sto b s.currentTarget 0 % 2^64
  epoch : rowEpoch.read (row s d k) = epochValue
  other : ∀ j, (∀ i, i < 5 → j%2^256 ≠ (k+i)%2^256) →
    sto d s.currentTarget j = sto b s.currentTarget j

def DatedFields (s : Sevm) (b d : Devm) (target : Nat) (fields : Nat → Nat)
    (stamp epoch oldRoot : Nat) : Prop :=
  ∃ e, WrittenFields s b e (mapSlot target 3) fields stamp epoch ∧ DateWrite s e d target stamp oldRoot

theorem DatedFields.other {target stamp epoch oldRoot : Nat}
    (h : DatedFields s b d target fields stamp epoch oldRoot)
    (j : Nat) (outside : ∀ i, i < 5 → j%2^256 ≠ (mapSlot target 3+i)%2^256)
    (date : j%2^256 ≠ mapSlot target 7 % 2^256) :
    sto d s.currentTarget j = sto b s.currentTarget j := by
  obtain ⟨_, w, a⟩ := h
  exact (a.other j date).trans (w.other j outside)

abbrev Written (s : Sevm) (b d : Devm) (k off stamp epoch : Nat) :=
  WrittenFields s b d k (keyWord s off) stamp epoch

private theorem packed {x a b c e : Nat} (ha : a < 2^160) (hb : b < 2^64) (hc : c < 2^8) (he : e < 2^8) :
    let w := put 232 8 (put 224 8 (put 160 64 (put 0 160 x a) b) c) e
    w / 2^0 % 2^160 = a ∧ w / 2^160 % 2^64 = b ∧ w / 2^224 % 2^8 = c ∧ w / 2^232 % 2^8 = e := by
  dsimp only [put]
  omega

private theorem initial (bounds : ∀ j, fields j < 2^256) :
    RowPrefix s (afterSstore s (afterSstore s b (Nat.toB256 k) (Nat.toB256 (fields 0)))
      (Nat.toB256 (1+k)) (Nat.toB256 (fields 32))) k fields := by
  have ne : k % 2^256 ≠ (k+1) % 2^256 := by omega
  simp only [RowPrefix,Nat.add_comm 1 k,sto_afterSstore,ite_eq_right ne,↓reduceIte,
    Nat.mod_eq_of_lt (bounds _),and_self]

theorem write {a hp c0 t e h r : B256} {q stamp epoch target oldRoot : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ q+128) (bound : ptr+192 < 2^256) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (bounds : ∀ j, fields j < 2^256) (room : Room M (q+128) (160+managerSpace))
    (stampBound : stamp < 2^256) (epochBound : epoch < 2^64)
    (info : MetaAt M q stamp (sto b s.currentTarget 0 % 2^64) epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: Nat.toB256 q ::
        Nat.toB256 stamp :: a :: hp :: c0 :: t :: e :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: h :: r :: S) M G)
      keyWrites (.done (.returned d))) : (∃ z, WrittenFields s b z k fields stamp epoch ∧
        DateWrite s z d target stamp oldRoot) ∧ Space d.memory managerSpace ∧
        d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) e a t c0,writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  have hS := fork.shanghaiOnwards
  walk 16 at p
  onorm at p
  have id := key.id
  have mat := key.material
  unfold mword at id mat
  simp only [read_snd,read_extend,id,mat] at p
  have key' : MemoryKey ((M.read ptr 32).2.read (ptr+32) 32).2 ptr fields :=
    ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩
  obtain ⟨_,_,_,pre,h1,k1,m1,w1,f1,l1,p⟩ := scope_step hS bound key' key'.account fits.account (initial bounds) p
  obtain ⟨_,_,_,pre,h2,k2,m2,w2,f2,l2,p⟩ := start_step hS bound k1 k1.first fits.first pre p
  obtain ⟨_,_,_,pre,h3,k3,m3,w3,f3,l3,p⟩ := height_step hS bound k2 k2.depth fits.depth pre p
  obtain ⟨c,_,_,pre,h4,k4,m4,w4,f4,l4,p⟩ := rights_step hS bound k3 k3.mask fits.mask pre p
  have data := m4.trans (m3.trans (m2.trans m1))
  obtain ⟨z,tags,date,space,logs⟩ := metadataWritten size lower outside k4 fits fork (by
    obtain ⟨wf,fp,lo,hi⟩ := room
    refine ⟨w4 (w3 (w2 (w1 (by mem_disch)))),?_,lo,hi⟩
    unfold Mem.read
    rw [data]
    exact fp) stampBound (Nat.mod_lt _ (by decide)) epochBound (info.kept data) p
  rw [l4,l3,l2,l1,afterSstore_logs,afterSstore_logs] at logs
  refine ⟨⟨z,⟨?_,?_,?_,tags.epochWord,?_⟩,date⟩,space,logs⟩
  case refine_2 =>
    change sto z s.currentTarget (k+3) / 1 % 2^256 = stamp
    rw [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),tags.stampWord]
  case refine_3 =>
    change sto z s.currentTarget (k+4) / 1 % 2^64 = _
    rw [Nat.div_one,tags.eraWord]
  case refine_4 =>
    intro j ne
    have n2 := ne 2 (by decide)
    rw [tags.other j (ne 3 (by decide)) (ne 4 (by decide)),f4 j n2,f3 j n2,f2 j n2,f1 j n2,
      Nat.add_comm 1 k,sto_afterSstore,ite_eq_right (ne 1 (by decide)),sto_afterSstore,
      ite_eq_right (show j%2^256 ≠ k%2^256 from ne 0 (by decide))]
  have same (i : Nat) (hi : i ≤ 2) : sto z s.currentTarget (k+i) = sto c s.currentTarget (k+i) :=
    tags.other _ (by omega) (by omega)
  constructor
  · change sto z s.currentTarget (k+0) / 1 % 2^256 = _
    rw [same 0 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),Nat.add_zero,pre.1]
  · change sto z s.currentTarget (k+1) / 1 % 2^256 = _
    rw [same 1 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),pre.2]
  all_goals
    simp only [Field.read,scope,start,height,rights,row,same 2 (by decide),h4,h3,h2,h1]
  · exact (packed fits.account fits.first fits.depth fits.mask).1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.2

end Blanc.Lift.FlatSafeOwner.Edit
