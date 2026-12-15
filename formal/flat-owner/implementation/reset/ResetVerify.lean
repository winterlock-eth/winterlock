import FlatV.ResetIssuer
import FlatV.ResetDigest

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G i free ptr n role field : Nat}
  {dest tag : B256} {S : List B256} {k : SigningKey} {f : SFunc} {r : Seg}

def budget (n : Nat) := 2048+(192+(abiSpace+n))

theorem prepare (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (hs : cdw s 4 < 2^128) (flag : role ≤ 1) (room : Room M free (budget n))
    (issuer : IssuerAt s initial M i free) (key : KeyFrame M ptr k) (le : ptr+192 ≤ free)
    (p : SFunc.RunCut prog s [] (St b (dest :: Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 63 f) r) :
    ∃ v gas next, v.getStor = initial.getStor ∧ v.logs = b.logs ∧ Room v.memory next (192+(abiSpace+n)) ∧
      IssuerAt s initial v.memory i next ∧ KeyFrame v.memory ptr k ∧
      SFunc.RunCut prog s [] (St v (Nat.toB256 (resetHash s (words s initial) role) :: S)
        v.memory gas) f r := by
  obtain ⟨_,v,a,p⟩ := call (k := 63) (by decide) rfl p
  obtain ⟨stack,⟨next,left,advance⟩,keep,st,_,_⟩ := digest (u := 192+(abiSpace+n)) fork room hs flag a
  rw [show sto b s.currentTarget = words s initial from
    funext (sto_of_stor (congrFun init) s.currentTarget)] at stack
  rw [St.self stack rfl] at p
  exact ⟨v,_,next,st.trans init,silentCall (k := 63) (by decide) rfl a,left,issuer.move keep advance,key.transport keep le,p⟩

theorem verify (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (room : Room b.memory free (192+(abiSpace+n)))
    (issuer : IssuerAt s initial b.memory i free) (key : KeyFrame b.memory ptr k)
    (p : SFunc.RunCut prog s [] (St b (dest :: sliceLen s field :: slicePtr s field ::
      Nat.toB256 0 :: Nat.toB256 (resetHash s (words s initial) role) :: Nat.toB256 ptr ::
      tag :: S) b.memory G) (.callNext 92 f) r) :
    Config.Approved s initial k (resetHash s (words s initial) role) field ∧
    ∃ u gas g, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Room u.memory g n ∧ IssuerAt s initial u.memory i g ∧
      SFunc.RunCut prog s [] (St u S u.memory gas) f r := by
  obtain ⟨yes,u,gas,g,st,logs,left,advance,keep,p⟩ := Config.approved_frame fork init key room p
  exact ⟨yes,u,gas,g,st,logs,left,issuer.move keep advance,p⟩

end Blanc.Lift.FlatSafeOwner.Reset
