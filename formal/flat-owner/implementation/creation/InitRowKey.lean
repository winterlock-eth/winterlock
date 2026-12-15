import FlatV.EditKey
import FlatV.InitRowMetadata
import FlatV.InitRowFull

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MemoryKey Widths RowPrefix put MetaAt WrittenFields row)
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {fields : Nat → Nat} {ptr k G : Nat} {S : List B256}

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

theorem writeFields {a hp c0 t e h : B256} {target : Nat} {q stamp epoch : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : target < 2^128) (lower : 128 ≤ ptr)
    (bound : ptr+192 < 2^256) (outside : ptr+192 ≤ q+128)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (bounds : ∀ j, fields j < 2^256) (room : Room M (q+128) 15160)
    (stampBound : stamp < 2^256) (epochBound : epoch < 2^64)
    (info : MetaAt M q stamp (sto b s.currentTarget 0 % 2^64) epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: Nat.toB256 q ::
        Nat.toB256 stamp :: a :: hp :: c0 :: t :: e :: Nat.toB256 0 :: Nat.toB256 ptr :: Nat.toB256 target :: h :: S) M G)
      keyWrites (.done (.returned d))) :
      ∃ u, WrittenFields s b u k fields stamp epoch ∧ Edit.DateWrite s u d target stamp 0 ∧
       d.stack = S ∧ Space d.memory 15000 ∧ FullWords s b u k fields epoch ∧
       d.logs = b.logs ++ registrationEvents s (Nat.toB256 stamp) a c0 t e (Nat.toB256 target) fields := by
  have hS := fork.shanghaiOnwards
  walk 16 at p
  onorm at p
  have id := key.id
  have mat := key.material
  unfold mword at id mat
  simp only [read_snd,read_extend,id,mat] at p
  have key' : MemoryKey ((M.read ptr 32).2.read (ptr+32) 32).2 ptr fields :=
    ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩
  obtain ⟨_,_,_,pre,logs1,h1,k1,m1,w1,f1,p⟩ := scope_step hS bound key' key'.account fits.account (initial bounds) p
  obtain ⟨_,_,_,pre,logs2,h2,k2,m2,w2,f2,p⟩ := start_step hS bound k1 k1.first fits.first pre p
  obtain ⟨_,_,_,pre,logs3,h3,k3,m3,w3,f3,p⟩ := height_step hS bound k2 k2.depth fits.depth pre p
  obtain ⟨c,_,_,pre,logs4,h4,k4,m4,w4,f4,p⟩ := rights_step hS bound k3 k3.mask fits.mask pre p
  have data := m4.trans (m3.trans (m2.trans m1))
  obtain ⟨u,tags,date,stk,space,tag,events⟩ := metadataWritten fork size lower (by
    obtain ⟨wf,fp,lo,hi⟩ := room
    refine ⟨w4 (w3 (w2 (w1 (by mem_disch)))),?_,lo,hi⟩
    unfold Mem.read
    rw [data]
    exact fp) outside k4 fits stampBound (Nat.mod_lt _ (by decide)) epochBound (info.kept data) p
  have full : FullWords s b u k fields epoch := by
    constructor <;> unfold FlatSafeOwner.words
    · rw [tags.other _ (by omega) (by omega),h4,h3,h2,h1,Nat.add_comm 1 k,
        sto_afterSstore,ite_eq_right (by omega),sto_afterSstore,ite_eq_right (by omega)]
    rw [tag,f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),f1 _ (by omega),Nat.add_comm 1 k,
        sto_afterSstore,ite_eq_right (by omega),sto_afterSstore,ite_eq_right (by omega)]
  rw [logs4,logs3,logs2,logs1,afterSstore_logs,afterSstore_logs] at events
  refine ⟨u,⟨?_,?_,?_,tags.epochWord,?_⟩,date,stk,space,full,events⟩
  case refine_2 =>
    change sto u s.currentTarget (k+3) / 1 % 2^256 = stamp
    rw [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),tags.stampWord]
  case refine_3 =>
    change sto u s.currentTarget (k+4) / 1 % 2^64 = _
    rw [Nat.div_one,tags.eraWord]
  case refine_4 =>
    intro j ne
    have n2 := ne 2 (by decide)
    rw [tags.other j (ne 3 (by decide)) (ne 4 (by decide)),f4 j n2,f3 j n2,f2 j n2,f1 j n2,
      Nat.add_comm 1 k,sto_afterSstore,ite_eq_right (ne 1 (by decide)),sto_afterSstore,
      ite_eq_right (show j%2^256 ≠ k%2^256 from ne 0 (by decide))]
  have same (i : Nat) (hi : i ≤ 2) : sto u s.currentTarget (k+i) = sto c s.currentTarget (k+i) :=
    tags.other _ (by omega) (by omega)
  constructor
  · change sto u s.currentTarget (k+0) / 1 % 2^256 = _
    rw [same 0 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),Nat.add_zero,pre.1]
  · change sto u s.currentTarget (k+1) / 1 % 2^256 = _
    rw [same 1 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),pre.2]
  all_goals
    simp only [Field.read,scope,start,height,rights,row,same 2 (by decide),h4,h3,h2,h1]
  · exact (packed fits.account fits.first fits.depth fits.mask).1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.2

end Blanc.Lift.Init.Member
