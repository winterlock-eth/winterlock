import FlatV.EditAuthorization
import FlatV.EditLogFrame

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G n ptr field digest : Nat} {tag dest : B256}
    {S : List B256} {k : SigningKey} {f : SFunc} {r : Seg}

/-- A reusable verifier answer with the ABI proof slice named by its
offset field. The key can be a current row or a proposed successor. -/
def Approved (s : Sevm) (b : Devm) (k : SigningKey) (digest field : Nat) : Prop :=
  let p := evmProfile s b k.id
  let sig := s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0
  Gate s b k.id ∧ (sliceLen s field).toNat ≤ 32768 ∧
    ∃ after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
      StaticAnswered s after (Nat.toB256 p.adapter).toAdr
        (adapterInputAt p k.material digest 0 k.height sig) (toU8 (be 32 1))

theorem approved_frame {free : Nat} (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (key : KeyFrame M ptr k) (space : Room M free (192+(abiSpace+n)))
    (p : SFunc.RunCut prog s [] (St b (dest :: sliceLen s field :: slicePtr s field ::
      Nat.toB256 0 :: Nat.toB256 digest :: Nat.toB256 ptr :: tag :: S) M G) (.callNext 92 f) r) :
    Approved s initial k digest field ∧ ∃ u gas g, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Room u.memory g n ∧
      free ≤ g ∧ Keeps M u.memory free ∧
      SFunc.RunCut prog s [] (St u S u.memory gas) f r := by
  obtain ⟨u,Y,gas,same,len,⟨_,h⟩,p⟩ := skip (k := 92) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨verified,g,left,advance,keep⟩ := verifier_frame space fork h
  refine ⟨?_,u,gas,g,same.trans init,silentCall (k := 92) (by decide) rfl h,left,advance,keep,p⟩
  have thin := Space.weaken ⟨_,space⟩ (by omega : 192+abiSpace ≤ 192+(abiSpace+n))
  obtain ⟨cap,post,storage,matchesCode,reply⟩ := answer_at (idx := 0) fork (by decide)
    thin key.lo key.hi key.bound key.fits key.id key.material key.height verified
  obtain ⟨_,room⟩ := thin
  obtain ⟨adm,ret⟩ := enabled room.wf key.lo key.hi key.bound key.id verified
  have eq : sto b s.currentTarget = sto initial s.currentTarget :=
    funext (sto_of_stor (congrFun init) s.currentTarget)
  have prof : evmProfile s b k.id = evmProfile s initial k.id := by
    unfold evmProfile words
    rw [eq]
  rw [prof] at matchesCode reply
  rw [eq] at adm ret
  exact ⟨⟨adm,ret⟩,cap,post,storage.trans init,matchesCode,reply⟩

theorem approved (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (key : KeyFrame M ptr k) (space : Space M (192+(abiSpace+n)))
    (p : SFunc.RunCut prog s [] (St b (dest :: sliceLen s field :: slicePtr s field ::
      Nat.toB256 0 :: Nat.toB256 digest :: Nat.toB256 ptr :: tag :: S) M G) (.callNext 92 f) r) :
    Approved s initial k digest field ∧ ∃ u gas, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Space u.memory n ∧
      SFunc.RunCut prog s [] (St u S u.memory gas) f r := by
  obtain ⟨_,room⟩ := space
  obtain ⟨answer,u,gas,g,st,logs,left,_,_,p⟩ := approved_frame fork init key room p
  exact ⟨answer,u,gas,st,logs,⟨g,left⟩,p⟩

end Blanc.Lift.FlatSafeOwner.Config
