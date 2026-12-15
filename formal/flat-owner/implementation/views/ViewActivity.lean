import FlatV.ViewRetired
import FlatV.LiveActive
import FlatV.ViewMismatch

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G id : Nat} {tag sel : B256}

def activeSelector : Nat := 0xe26e4cf9

private def Inactive (start : Nat) (sel : B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (g : Nat), start ≤ g+7500 ∧ m.size = 96 ∧ Room m 128 32 ∧
    o = .returned (St u [Nat.toB256 0,sel] m g)

private theorem skipProfile {start : Nat} (size : M.size = 96)
    (room : Room M 128 32) (gas : 40 ≤ G) (spent : start ≤ G+7460) :
    Reaches prog s (St b [Nat.toB256 0,Nat.toB256 0,Nat.toB256 id,tag,sel] M G)
      t_10f4_c18 (Inactive start sel) := by
  fpay 40
  fwalk 4
  fby rx_branchTo_succ (g := t_0855_c7) (by decide) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,?_,size,room,rfl⟩
  omega

/-- Failed admission and permanent retirement both skip the code probes. -/
private theorem inactive (fork : CoveredFork s.benvStat.fork)
    (space : Room M 128 32) (size : M.size = 96) (failed : ¬ Gate s b id) (gas : 7500 ≤ G) :
    Reaches prog s (St b [Nat.toB256 id,tag,sel] M G) t_10bb_c56 (Inactive G sel) := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size%32=0 := by omega
  fpay 10
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 2
  scratch0 aligned, lo
  fwalk 2
  scratch32 aligned, lo
  fwalk 2
  scratchK aligned, lo, id, 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 150
  fwalk 10
  obtain ⟨sz,sp,_⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 5) space lo
  by_cases admitted : sto b s.currentTarget (mapSlot id 5) % 2^64 = sto b s.currentTarget 0 % 2^64
  · have retired : sto b s.currentTarget (mapSlot id 6) % 256 ≠ 0 := fun h => failed ⟨admitted,h⟩
    fby rx_btz (by onorm; rw [mask64]; omega)
    have low := sz.symm ▸ lo
    have al := sz.symm ▸ aligned
    fwalk 4
    scratch0 al, low
    fwalk 2
    scratch32 al, low
    fwalk 2
    scratchK al, low, id, 6
    refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
    fpay 20
    fwalk 3
    obtain ⟨sz',sp',_⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 6) sp low
    onorm
    rw [Nat.and_comm, and_8]
    rw [ite_eq_right (by omega)]
    refine skipProfile (sz'.trans (sz.trans size)) sp' (by omega) (by omega)
  fby rx_branchTo_succ (g := t_10f4_c18) (by onorm; rw [mask64]; omega) rfl
  onorm
  rw [mask64]
  rw [ite_eq_right (by omega)]
  refine skipProfile (sz.trans size) sp (by omega) (by omega)

open scoped Classical

/-- Only code lengths that the activity check can read need to fit a word. -/
def ProbeBounds (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  let p := evmProfile s b id
  Gate s b id → (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256 ∧
    (CodeMatches b (Nat.toB256 p.adapter).toAdr (Nat.toB256 p.runtime) →
      Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)

private theorem checkedProfile (fork : CoveredFork s.benvStat.fork)
    (gate : Gate s b id) (bounds : ProbeBounds s b id) (gas : 40000 ≤ G) :
    let flag := if ProfileMatches b (evmProfile s b id) then 1 else 0
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+40000 ∧ m.size = 320 ∧ Room m 320 32 ∧
      SFunc.RunExact prog s (St b [Nat.toB256 id,tag,sel] startMem G) t_10bb_c56
        (.returned (St u [Nat.toB256 flag,sel] m g)) := by
  let flag := if ProfileMatches b (evmProfile s b id) then 1 else 0
  let P : Outcome → Prop := fun o => ∃ (c : Devm) (m : Mem) (g : Nat),
    G ≤ g+40000 ∧ m.size = 320 ∧ Room m 320 32 ∧
    o = .returned (St c [Nat.toB256 flag,sel] m g)
  suffices Reaches prog s (St b [Nat.toB256 id,tag,sel] startMem G) t_10bb_c56 P by
    obtain ⟨_,⟨c,m,g,left,size,sp,rfl⟩,done⟩ := this
    exact ⟨c,m,g,left,size,sp,done⟩
  have room : Room startMem 128 (192+32) := { startRoom with high := by decide }
  refine activeGate fork room (by rw [startSize]) (by rw [startSize]) gate (by wroom) (by omega) ?_
  intro u m0 g0 x y us sz0 sp0 k0 fee0
  rw [startSize] at sz0
  refine activeInit fork sp0 (by omega) (by omega) (by wroom) (by omega) ?_
  intro m g1 sz sp k fee1
  refine activeFetch (M := m) (id := id) (f := 128) fork (by omega) (by decide) (by omega)
    (by wroom) (by omega) ?_
  intro v g vs fetchFee
  have state := vs.trans us
  let out := profileBuffer s u m 128 id
  have size : out.size = 320 := by
    unfold out
    rw [profileSize (δ:=0) _ _ _ (by decide) (by decide) (by omega) (by omega),sz,sz0]
    rfl
  obtain ⟨post,_,fields⟩ := profileFrame s u id sp
  have wordsEq : words s u = words s b :=
    funext (sto_of_stor (congrFun (fromState us)) s.currentTarget)
  have prof : evmProfile s u id = evmProfile s b id := by
    unfold evmProfile; rw [wordsEq]
  rw [prof] at fields
  have code (a : Adr) : v.getCode a = b.getCode a := by
    unfold Devm.getCode Devm.getAcct; rw [state]
  obtain ⟨adapter,dep⟩ := bounds gate
  have probe : ∃ c h, h ≥ g-17-11000 ∧
      SFunc.RunExact prog s (St v [Nat.toB256 128,Nat.toB256 2133,y,Nat.toB256 id,tag,sel] out (g-17))
        t_159a_c102 (.returned (St c [Nat.toB256 flag,y,Nat.toB256 id,tag,sel] out h)) := by
    unfold flag
    split
    · rename_i good
      obtain ⟨c,h,_,left,run⟩ := presence_if (s := s) (b := v) (G := g-17) (tag := Nat.toB256 2133)
        (S := [y,Nat.toB256 id,tag,sel]) fork size rfl le_rfl (by decide) fields
        (good.transport state.symm) (by rw [code]; exact adapter) (by rw [code]; exact dep good.1)
        (by wroom) (by omega)
      exact ⟨c,h,left,run⟩
    · rename_i bad
      exact presenceMiss fork size fields (fun h => bad (h.transport state))
        (by rw [code]; exact adapter) (fun ok => by rw [code]; exact dep (code_transport state ok)) (by wroom) (by omega)
  obtain ⟨c,h,left,run⟩ := probe
  refine ⟨_,⟨c,out,h-19,by omega,size,post,rfl⟩,?_⟩
  rw [show g = g-17+17 by omega]
  owalk 3
  refine rx_callRet rfl run ?_
  rw [show h = h-19+19 by omega]
  owalk 5
  exact rx_ret

/-- Active exactly when the profile is admitted, unretired and present.
Both the adapter and the optional dependency use the actual account code. -/
theorem active (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = activeSelector) (gas : 41000 ≤ b.gasLeft)
    (bounds : ProbeBounds s b (cdw s 4)) :
    let id := cdw s 4
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = boolWord (if Gate s b id ∧ ProfileMatches b (evmProfile s b id)
        then 1 else 0) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  dsimp only
  refine readView (k := 160) (cost := 110) (f := t_04c4_c160) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  let g := b.gasLeft - (110+74) - 91
  rw [show b.gasLeft - (110+74) = g+91 by unfold g; omega]
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeWord fork lo hi (by decide))
  fwalk 2
  by_cases gate : Gate s b (cdw s 4)
  · obtain ⟨u,m,h,left,size,sp,call⟩ := checkedProfile (G := g)
      (sel := Nat.toB256 activeSelector) (tag := Nat.toB256 1204) fork gate bounds (by unfold g; omega)
    simp only [gate,true_and]
    fby rx_callRet rfl call
    refine returnBool (j := 57) rfl (by decide) sp (.inr ⟨rfl,size⟩) ?_ ?_
    · split <;> decide
    unfold g at left
    omega
  have room : Room startMem 128 32 := { startRoom with high := by decide }
  obtain ⟨_,⟨u,m,h,left,size,sp,rfl⟩,call⟩ := inactive (G := g)
    (sel := Nat.toB256 activeSelector) (tag := Nat.toB256 1204) fork room startSize gate
    (by unfold g; omega)
  rw [ite_eq_right (fun h => gate h.1)]
  fby rx_callRet rfl call
  refine returnBool (j := 57) rfl (by decide) sp (.inl ⟨rfl,size⟩) (by decide) ?_
  unfold g at left
  omega

end Blanc.Lift.FlatSafeOwner.Views
