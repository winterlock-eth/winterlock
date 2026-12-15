import FlatV.EditAllowed
import FlatV.EditLogFrame
import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

/-- Live rows as seen at entry, with stale tags interpreted as the empty row. -/
def lookup (s : Sevm) (b : Devm) (offset : Nat) :=
  lookupData (sto b s.currentTarget) (cdw s offset)

/-- The three key fields read by the verifier. -/
structure SigningKey where
  id : Nat
  material : Nat
  height : Nat

def issuerKey (s : Sevm) (b : Devm) : SigningKey :=
  let r := lookup s b 4
  ⟨r.id,r.material,r.height⟩

def proposedKey (s : Sevm) : SigningKey :=
  ⟨keyWord s 68 0,keyWord s 68 32,keyWord s 68 128⟩

structure KeyFrame (m : Mem) (ptr : Nat) (k : SigningKey) : Prop where
  lo : 128 ≤ ptr
  hi : ptr+192 < 2^256
  bound : k.id < 2^256
  fits : k.height < 256
  id : mword m ptr = Nat.toB256 k.id
  material : mword m (ptr+32) = Nat.toB256 k.material
  height : mword m (ptr+128) = Nat.toB256 k.height

theorem KeyFrame.transport {m m' : Mem} {ptr f : Nat} {k : SigningKey}
    (key : KeyFrame m ptr k) (keep : Keeps m m' f) (le : ptr+192 ≤ f) : KeyFrame m' ptr k := by
  obtain ⟨lo,hi,bound,fits,id,material,height⟩ := key
  refine ⟨lo,hi,bound,fits,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
  · exact id
  · exact material
  · exact height

private theorem issuer_bounds (s : Sevm) (b : Devm) :
    (issuerKey s b).id < 2^256 ∧ (issuerKey s b).height < 256 := by
  simp only [issuerKey,lookup,lookupData]
  split_ifs
  · exact ⟨sto_lt ..,Nat.mod_lt _ (by decide)⟩
  all_goals exact ⟨by decide,by decide⟩

/-- The compiler reads the issuer pointer, profile and stamp again after
both verifier calls to construct the registration link. -/
structure IssuerAt (s : Sevm) (b : Devm) (m : Mem) (i f : Nat) : Prop where
  low : 128 ≤ i
  high : i+128+192 ≤ f
  ptr : mword m i = Nat.toB256 (i+128)
  stamp : mword m (i+32) = Nat.toB256 (lookup s b 4).stamp
  id : mword m (i+128) = Nat.toB256 (issuerKey s b).id

theorem IssuerAt.move {m m' : Mem} {i f g : Nat} (h : IssuerAt s b m i f)
    (keep : Keeps m m' f) (le : f ≤ g) : IssuerAt s b m' i g := by
  obtain ⟨lo,hi,ptr,stamp,id⟩ := h
  refine ⟨lo,hi.trans le,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
  · exact ptr
  · exact stamp
  · exact id

def checkRun (s : Sevm) (b : Devm) : Prop :=
  let issuer := lookup s b 4
  let target := lookup s b 36
  ∃ base m gas ptr t tail post,
    ptr+192 < 2^256 ∧
    mword m (ptr+160) = Nat.toB256 issuer.rights ∧
    mword m (ptr+64) = Nat.toB256 issuer.scope ∧
    SFunc.Run prog s (St base ((Nat.toB256 target.stamp =? 0) :: Nat.toB256 68 :: Nat.toB256 ptr ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: tail) m gas) t_1ae8_c123 (.returned post)

theorem rows {a b1 c e f : B256} (fork : CoveredFork s.benvStat.fork)
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (space : Space M (960+(960+n)))
    (run : SFunc.Run prog s (St b (a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0d96_c65 (.returned d)) :
    checkRun s b ∧ ∃ base g i next, base.getStor = b.getStor ∧ base.logs = b.logs ∧
    Room base.memory next n ∧ IssuerAt s b base.memory i next ∧
    KeyFrame base.memory (i+128) (issuerKey s b) ∧
    SFunc.RunCut prog s [] (St base ((Nat.toB256 (lookup s b 36).stamp =? 0) :: Nat.toB256 i :: a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) base.memory g)
        t_0dc5_c65 (.done (.returned d)) := by
  obtain ⟨_,room⟩ := space
  have p := run.cut
  ow at p
  obtain ⟨_,b1',r1,p⟩ := call (k := 75) (by decide) rfl p
  rw [show 960+(960+n) = 320+(320+(320+(320+(320+(320+n))))) by omega] at room
  obtain ⟨h1,i,st1,k1,_⟩ := rowLookup fork room hs r1
  rw [St.self st1 rfl] at p
  ow at p
  obtain ⟨_,b2,r2,p⟩ := call (k := 75) (by decide) rfl p
  obtain ⟨h2,j,st2,k2,le,keep⟩ := rowLookup fork k1.room ht r2
  rw [St.self st2 rfl] at p
  ow at p
  obtain ⟨base,Y,_,h3,len,⟨gas,guard⟩,p⟩ := skip (k := 123) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  have wf := k2.room.wf
  have left := allowed_memory (f := j+320) (n := n) (run := guard)
  obtain ⟨ready,below⟩ := left ⟨by mem_disch,k2.room.free,k2.room.low,k2.room.high⟩
  have lo := k1.lo
  have high := k2.room.high
  have bound := k1.room.high
  have ptr := (keep i lo (by omega)).trans k1.ptr
  have intact : Keeps b2.memory base.memory (j+320) := below
  have bounds := issuer_bounds s b
  have old : KeyFrame b1'.memory (i+128) (issuerKey s b) :=
    ⟨by omega,by omega,bounds.1,bounds.2,k1.id,k1.material,k1.height⟩
  have finalKey := old.transport (keep.thenKeep intact (by omega)) (by omega)
  onorm at guard p
  have st := k2.stamp
  have same : sto b1' s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun h1) s.currentTarget)
  rw [same] at st
  unfold mword at ptr st
  simp only [Nat.add_comm 32 j,read_snd,read_extend,ptr,st] at guard p
  refine ⟨?_,base,_,i,_,h3.trans (h2.trans h1),?_,ready,⟨lo,by omega,
    (intact _ lo (by omega)).trans ptr,?_,finalKey.id⟩,finalKey,p⟩
  swap
  · have l1 := silentCall (k := 75) (by decide) rfl r1
    have l2 := silentCall (k := 75) (by decide) rfl r2
    have l3 := silentCall (k := 123) (by decide) rfl guard
    exact l3.trans (l2.trans l1)
  swap
  · exact ((keep.thenKeep intact (by omega)) _ (by omega) (by omega)).trans k1.stamp
  refine ⟨_,_,_,i+128,_,_,_,by omega,?_,?_,guard⟩
  · rw [show i+128+160 = i+288 by omega]
    exact (keep _ (by omega) (by omega)).trans k1.rights
  · rw [show i+128+64 = i+192 by omega]
    exact (keep _ (by omega) (by omega)).trans k1.scope

end Blanc.Lift.FlatSafeOwner.Edit
