import FlatV.LiveActiveGate
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {f n id G : Nat} {tag x y : B256}
    {S : List B256} {P : Outcome → Prop}

theorem activeInit (fork : CoveredFork s.benvStat.fork)
    (space : Room M f n) (lo : 96 ≤ M.size)
    (aligned : M.size % 32 = 0) (room : S.length ≤ 40) (gas : 150 ≤ G)
    (tail : ∀ (m : Mem) g, m.size = M.size → Room m f n → Keeps M m f → G ≤ g+150 →
      Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 (mapSlot id 4) :: Nat.toB256 32 ::
       Nat.toB256 4 :: Nat.toB256 64 :: y :: Nat.toB256 id :: tag :: S)
       (m.write 64 (Nat.toB256 (f+192)).toBytes) g) (tailAt 22 t_10fb_c18) P) :
    Reaches prog s (St b (x :: y :: Nat.toB256 id :: tag :: S) M G) t_10fb_c18 P := by
  have push := fork.rules_push0
  obtain ⟨sz,sp,keep⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 4) space lo
  fpay 150
  fwalk 4
  scratch0 aligned, lo
  fwalk 4
  scratch32 aligned, lo
  fwalk 4
  scratchK aligned, lo, id, 4
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl sz aligned (by omega) sp.free (by wroom)
  fwalk 4
  fby rx_mstoreN (i' := 64) (c := 3) rfl sz
    (by rw [memExtSize_of_le aligned lo, Nat.sub_self]) rfl
  onorm
  exact tail _ _ sz sp keep (by omega)

theorem activeFinish (fork : CoveredFork s.benvStat.fork)
    (aligned : M.size % 32 = 0) (inside : f+192 ≤ M.size) (bound : M.size < 2^256)
    {p : Profile} (fields : Config.ProfileAt M f p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (room : S.length ≤ 40) (gas : 11100 ≤ G) :
    ∃ (c : Devm) (g : Nat), G ≤ g+11100 ∧ c.state = b.state ∧
      SFunc.RunExact prog s (St b (Nat.toB256 f :: y :: Nat.toB256 id :: tag :: S) M G)
        (tailAt 84 t_10fb_c18) (.returned (St c (Nat.toB256 1 :: S) M g)) := by
  obtain ⟨c,g,st,left,run⟩ := presence_if (tag := Nat.toB256 2133)
    (S := y :: Nat.toB256 id :: tag :: S) (G := G-17)
    fork rfl aligned inside bound fields matchCode adapter dep (by wroom) (by omega)
  refine ⟨c,g-19,by omega,st,?_⟩
  rw [show G = G-17+17 by omega]
  owalk 3
  refine rx_callRet rfl run ?_
  rw [show g = g-19+19 by omega]
  owalk 5
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live
