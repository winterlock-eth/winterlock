import FlatV.EditFields
import FlatV.EditMetadata

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {off ptr k G : Nat} {S : List B256}

def row (s : Sevm) (d : Devm) (k : Nat) : Flat.Storage.Words := fun i => sto d s.currentTarget (k+i)

structure Stored (s : Sevm) (d : Devm) (k off : Nat) : Prop where
  id : profile.read (row s d k) = keyWord s off 0
  material : Flat.Storage.material.read (row s d k) = keyWord s off 32
  account : scope.read (row s d k) = keyWord s off 64
  first : start.read (row s d k) = keyWord s off 96
  depth : height.read (row s d k) = keyWord s off 128
  mask : rights.read (row s d k) = keyWord s off 160

private theorem packed {x a b c e : Nat} (ha : a < 2^160) (hb : b < 2^64) (hc : c < 2^8) (he : e < 2^8) :
    let w := put 232 8 (put 224 8 (put 160 64 (put 0 160 x a) b) c) e
    w / 2^0 % 2^160 = a ∧ w / 2^160 % 2^64 = b ∧ w / 2^224 % 2^8 = c ∧ w / 2^232 % 2^8 = e := by
  dsimp only [put]
  omega

private theorem initial :
    RowPrefix s (afterSstore s (afterSstore s b (Nat.toB256 k) (Nat.toB256 (keyWord s off 0)))
      (Nat.toB256 (1+k)) (Nat.toB256 (keyWord s off 32))) k off := by
  have ne : k % 2^256 ≠ (k+1) % 2^256 := by omega
  simp only [RowPrefix,Nat.add_comm 1 k,sto_afterSstore,ite_eq_right ne,↓reduceIte,
    keyWord,Nat.mod_eq_of_lt (cdw_lt ..),and_self]

theorem write {a : B256} (fork : CoveredFork s.benvStat.fork)
    (bound : ptr+192 < 2^256) (key : KeyAt s M ptr off) (fits : Fits s off)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: a :: S) M G)
      keyWrites (.done (.returned d))) : Stored s d k off := by
  have hS := fork.shanghaiOnwards
  walk 16 at p
  onorm at p
  have id := key.id
  have mat := key.material
  unfold mword at id mat
  simp only [read_snd,read_extend,id,mat] at p
  have key' : KeyAt s ((M.read ptr 32).2.read (ptr+32) 32).2 ptr off :=
    ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩
  obtain ⟨_,_,_,pre,h1,k1,p⟩ := scope_step hS bound key' key'.account fits.account initial p
  obtain ⟨_,_,_,pre,h2,k2,p⟩ := start_step hS bound k1 k1.first fits.first pre p
  obtain ⟨_,_,_,pre,h3,k3,p⟩ := height_step hS bound k2 k2.depth fits.depth pre p
  obtain ⟨_,_,_,pre,h4,_,p⟩ := rights_step hS bound k3 k3.mask fits.mask pre p
  have same := metadataSame fork p
  constructor
  · change sto d s.currentTarget (k+0) / 1 % 2^256 = _
    rw [same 0 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),Nat.add_zero,pre.1]
  · change sto d s.currentTarget (k+1) / 1 % 2^256 = _
    rw [same 1 (by decide),Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..),pre.2]
  all_goals
    simp only [Field.read,scope,start,height,rights,row,same 2 (by decide),h4,h3,h2,h1]
  · exact (packed fits.account fits.first fits.depth fits.mask).1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.1
  · exact (packed fits.account fits.first fits.depth fits.mask).2.2.2

end Blanc.Lift.FlatSafeOwner.Edit
