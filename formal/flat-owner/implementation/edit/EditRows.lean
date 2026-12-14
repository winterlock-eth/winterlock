import FlatV.EditAllowed
import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

/-- Live rows as seen at entry, with stale tags interpreted as the empty row. -/
def lookup (s : Sevm) (b : Devm) (offset : Nat) :=
  lookupData (sto b s.currentTarget) (cdw s offset)

def checkRun (s : Sevm) (b : Devm) : Prop :=
  let issuer := lookup s b 4
  let target := lookup s b 36
  ∃ base m gas ptr t tail post,
    ptr+192 < 2^256 ∧
    mword m (ptr+160) = Nat.toB256 issuer.rights ∧
    mword m (ptr+64) = Nat.toB256 issuer.scope ∧
    SFunc.Run prog s (St base ((Nat.toB256 target.stamp =? 0) :: Nat.toB256 68 :: Nat.toB256 ptr ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: tail) m gas) t_1a10_c120 (.returned post)

theorem rows {a b1 c e f : B256} (fork : CoveredFork s.benvStat.fork)
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (space : Space M (960+(960+n)))
    (run : SFunc.Run prog s (St b (a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0ce6_c61 (.returned d)) :
    checkRun s b ∧ ∃ base g empty ptr, base.getStor = b.getStor ∧ Space base.memory n ∧
    SFunc.RunCut prog s [] (St base (empty :: ptr :: a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) base.memory g)
        t_0d15_c61 (.done (.returned d)) := by
  obtain ⟨_,room⟩ := space
  have p := run.cut
  ow at p
  obtain ⟨_,b1',r1,p⟩ := call (k := 74) (by decide) rfl p
  rw [show 960+(960+n) = 320+(320+(320+(320+(320+(320+n))))) by omega] at room
  obtain ⟨h1,i,st1,k1,_⟩ := rowLookup fork room hs r1
  rw [St.self st1 rfl] at p
  ow at p
  obtain ⟨_,b2,r2,p⟩ := call (k := 74) (by decide) rfl p
  obtain ⟨h2,j,st2,k2,_,keep⟩ := rowLookup fork k1.room ht r2
  rw [St.self st2 rfl] at p
  ow at p
  obtain ⟨base,Y,_,h3,len,⟨gas,guard⟩,p⟩ := skip (k := 120) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  have wf := k2.room.wf
  have left := allowed_space (n := n) (run := guard)
  have ready := left ⟨_,by mem_disch,k2.room.free,k2.room.low,k2.room.high⟩
  refine ⟨?_,base,_,_,_,h3.trans (h2.trans h1),ready,p⟩
  have lo := k1.lo
  have high := k2.room.high
  have bound := k1.room.high
  onorm at guard
  have st := k2.stamp
  have ptr := (keep i lo (by omega)).trans k1.ptr
  have same : sto b1' s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun h1) s.currentTarget)
  rw [same] at st
  unfold mword at ptr st
  simp only [Nat.add_comm 32 j,read_snd,read_extend,ptr,st] at guard
  refine ⟨_,_,_,i+128,_,_,_,by omega,?_,?_,guard⟩
  · rw [show i+128+160 = i+288 by omega]
    exact (keep _ (by omega) (by omega)).trans k1.rights
  · rw [show i+128+64 = i+192 by omega]
    exact (keep _ (by omega) (by omega)).trans k1.scope

end Blanc.Lift.FlatSafeOwner.Edit
