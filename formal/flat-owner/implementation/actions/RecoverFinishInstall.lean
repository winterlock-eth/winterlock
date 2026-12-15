import FlatV.RecoverFinishReady

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Edit (factHash)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {M : Mem} {f ptr G : Nat} {tag plan : B256} {S : List B256}

abbrev priorValue (s : Sevm) (b : Devm) := (stored s b (cdw s 4)).stamp
abbrev releaseFact (s : Sevm) (b : Devm) := factHash 3 (stored s b (cdw s 4)).id
abbrev acceptFact (s : Sevm) := factHash 4 (cdw s 100)

theorem finishInstall (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (1504+managerSpace)) (sz : M.size=f+24) (af : (f+24)%32=0)
    (high : f ≤ 78000) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (root : Reset.RootAt s M ptr) (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (ok : Ready s b) (same : words s u = Reset.beginWords s (words s b))
    (code : ∀ a, u.getCode a=b.getCode a)
    (stack : S.length ≤ 14) (gas : 520000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g : Nat), G ≤ g+520000 ∧ m.size=f+1696+24 ∧
      Room m (f+1504) managerSpace ∧ CanManage s c (cdw s 68) ∧
      SFunc.RunExact prog s (St u (Nat.toB256 ptr :: Nat.toB256 (cdw s 68) ::
        Nat.toB256 5523 :: Nat.toB256 (acceptFact s) :: Nat.toB256 (releaseFact s b) ::
        Nat.toB256 (priorValue s b) :: Nat.toB256 (Reset.priorRoot s b) :: plan :: tag :: S) M G) t_1adf_c149 (.returned (St c S m g)) := by
  have key : Edit.MemoryKey M ptr (Reset.rootFields s) :=
    ⟨root.key.id,root.key.material,root.scope,root.start,root.key.height,root.rights⟩
  have fits : Edit.Widths (Reset.rootFields s) := by
    constructor <;> simp [Reset.rootFields]
  have bounds : ∀ j, Reset.rootFields s j < 2^256 := by
    intro j
    unfold Reset.rootFields
    split_ifs <;> first | exact cdw_lt .. | decide
  obtain ⟨c,m,g,cost,size,space,codes,⟨v,head,written⟩,run⟩ :=
    Update.install (b:=u) (G:=G-24) (tag:=Nat.toB256 5523) (j:=Nat.toB256 (acceptFact s))
      (extra:=acceptFact s) (auth:=releaseFact s b) (prior:=priorValue s b)
      (oldRoot:=Reset.priorRoot s b)
      (S:=Nat.toB256 (releaseFact s b) :: Nat.toB256 (priorValue s b) :: Nat.toB256 (Reset.priorRoot s b) :: plan :: tag :: S)
      fork write room (by omega) (by omega) high (by omega) af (by decide)
      row lo outside key fits bounds (by rw [same]; exact ok.countBound)
      (by rw [same]; exact ok.stampNZ) (by rw [same]; exact ok.dateNZ)
      (by wroom) (by omega)
  refine ⟨c,m,g-19,by omega,size,space,?_,?_⟩
  · exact Update.targetManager head written codes row (by change Nat.testBit 3 0 = true; decide)
      (ok.afterBegin era same code) (by rw [same]; exact ok.safe)
  · rw [show G = G-24+24 by omega]
    owalk 6
    refine rx_callRet rfl run ?_
    rw [show g = g-19+19 by omega, Nat.add_sub_cancel]
    owalk 6
    exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Recover
