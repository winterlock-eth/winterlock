import FlatV.InitFront
import FlatV.InitProfile
import FlatV.InitStart

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {pk : Nat} {p : Profile}

/-- Only the width of the encoded words is needed here. The decoder
checks the narrower address widths. -/
structure Bounds (p : Profile) (pk : Nat) : Prop where
  adapter : p.adapter < 2^256
  runtime : p.runtime < 2^256
  dependency : p.dependency < 2^256
  dependencyRuntime : p.dependencyRuntime < 2^256
  parameters : p.parameters < 2^256
  material : pk < 2^256

theorem path (image : s.code = creation (args p pk)) (bounds : Bounds p pk)
    (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (empty : ∀ j, words s b j = 0) (run : Exec 0 s b (.ok d)) :
    p.oneTime = false ∧ pk ≠ 0 ∧ ProfileMatches b p ∧ p.adapter < 2^160 ∧
      p.dependency < 2^160 ∧ Start s d p pk b.logs := by
  obtain ⟨_,_,dec,q⟩ := Member.dispatch image fresh fork run
  obtain ⟨_,_,rfl,wf,fp,fields,_⟩ := Member.decode (abi p pk bounds.adapter bounds.dependency) dec
  obtain ⟨reuse,nz,matched,c,m,_,st,logs,wf,free,data,q⟩ := Member.profile fork wf fp fields q
  have same : c.getStor = b.getStor := by
    funext a
    show (c.state.get a).stor = (b.state.get a).stor
    rw [st]
  have zero : ∀ j, words s c j = 0 :=
    fun j => (sto_of_stor (congrFun same) s.currentTarget j).trans (empty j)
  obtain ⟨_,_,_,_,_,_,_,addr,dep⟩ := fields
  rw [← logs]
  exact ⟨reuse,nz,matched,addr,dep,Member.start fork wf free data reuse
    bounds.runtime bounds.dependencyRuntime bounds.parameters zero q⟩

end Blanc.Lift.Init.Member
