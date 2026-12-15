import FlatV.BuildBook
import FlatV.BuildDecode
import FlatV.BuildCheck
import FlatV.InstallExact
import FlatV.BuildHash

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Frame stamp empty_storage)
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Conditions checked along the successful branch, plus word and code
length bounds and storage separation. No execution is a premise. -/
structure Ready (s : Sevm) (b : Devm) (p : Profile) (pk : Nat) : Prop where
  bounds : Bounds p pk
  adapter : p.adapter < 2^160
  dependency : p.dependency < 2^160
  reusable : p.oneTime = false
  material : pk ≠ 0
  checked : ProfileMatches b p
  adapterSize : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256
  dependencySize : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256
  pinned : Pinned b
  fact : Edit.factHash 0 (profileHash p) ≠ 0
  root : stamp s p pk ≠ 0
  dated : FlatSafeOwner.Init.historyRoot s p pk ≠ 0
  distinct : Distinct s p pk

variable {s : Sevm} {b : Devm} {p : Profile} {pk G : Nat}

theorem build_raw (image : s.code = creation (args p pk)) (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (zero : s.value = 0) (valid : Ready s b p pk)
    (empty : ∀ j, words s b j = 0) (gas : 586000 ≤ G) :
    ∃ raw, SFunc.RunExact prog s (St b [] Mem.empty G) t_0000_c0 (.halted raw) ∧
      G - raw.gasLeft ≤ 586000 := by
  obtain ⟨m,g,left,sz,wm,fm,fields,dec⟩ :=
    build_decode (G := G-154) (b := b) (tag := Nat.toB256 46) fork
      (abi p pk valid.bounds.adapter valid.bounds.dependency) (buf_size p pk) (by decide +kernel)
      valid.adapter valid.dependency (by omega)
  suffices q : Reaches prog s (St b [Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] m g)
      t_002e_c0 (Funded (G-586000)) by
    obtain ⟨_,⟨raw,rfl,paid⟩,run⟩ := q
    refine ⟨raw,?_,by rw [Nat.sub_le_iff_le_add] at paid; omega⟩
    rw [show G = G-154+154 by omega]
    exact build_front image fork zero dec run
  rw [ge_iff_le,Nat.sub_sub,Nat.sub_le_iff_le_add] at left
  refine build_check fork sz fields valid.reusable valid.material valid.bounds.material
    valid.checked valid.adapterSize valid.dependencySize (by omega) ?_
  intro u h st cost
  rw [ge_iff_le,Nat.sub_le_iff_le_add] at cost
  rw [show h = h-432+432 by omega]
  refine build_hash fork sz wm fm fields valid.reusable ?_
  intro n sn wn fn data
  refine build_book image fork write sn wn fn data valid.reusable valid.bounds ?_
    (valid.pinned.state st) valid.fact valid.distinct valid.root valid.dated (by omega)
  intro j
  have same : u.getStor = b.getStor := by
    funext a
    show (u.state.get a).stor = (b.state.get a).stor
    rw [st]
  exact (sto_of_stor (congrFun same) s.currentTarget j).trans (empty j)

/-- Launch at PC zero of the creation frame. The budget includes the
45-byte code deposit. Transaction and CREATE overhead are outside it. -/
theorem build_install {msg : Msg} {reads : Agile.Row → Scheme → Prop}
    (image : msg.code = creation (args p pk)) (create : msg.codeAddress = none)
    (fork : CoveredFork msg.benv.stat.fork) (write : msg.isStatic = false)
    (zero : msg.value = 0) (valid : Ready (frame msg) (entry msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v) (gas : 595000 ≤ msg.gas) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post p pk reads ∧
      msg.gas - 595000 ≤ post.gasLeft := by
  have empty : ∀ j, words (frame msg) (entry msg) j = 0 := by
    intro j
    have e : (entry msg).getStor (frame msg).currentTarget = .empty := empty_storage msg
    change (((entry msg).getStor (frame msg).currentTarget).get (Nat.toB256 j)).toNat = 0
    rw [e,Stor.get_eq_getD_find?,Stor.find?_empty]
    rfl
  obtain ⟨raw,run,paid⟩ :=
    build_raw (G := msg.gas) image fork write zero valid empty (by omega)
  have exactRun : SProg.RunExact prog (frame msg) (entry msg) raw := ⟨t_0000_c0,rfl,run⟩
  obtain ⟨post,h,ok,_,left⟩ := installs_exact (cost := 586000) image valid.bounds create fork
    zero valid.distinct frames gas exactRun paid
  exact ⟨post,h,ok,left⟩

end Blanc.Lift.Init.Member
