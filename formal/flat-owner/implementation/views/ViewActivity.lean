import FlatV.ViewRetired
import FlatV.LiveActive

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
      t_1017_c17 (Inactive start sel) := by
  fpay 40
  fwalk 4
  fby rx_branchTo_succ (g := t_082b_c6) (by decide) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,?_,size,room,rfl⟩
  omega

/-- Failed admission and permanent retirement both skip the code probes. -/
private theorem inactive (fork : CoveredFork s.benvStat.fork)
    (space : Room M 128 32) (size : M.size = 96) (failed : ¬ Gate s b id) (gas : 7500 ≤ G) :
    Reaches prog s (St b [Nat.toB256 id,tag,sel] M G) t_0fde_c54 (Inactive G sel) := by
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
  fby rx_branchTo_succ (g := t_1017_c17) (by onorm; rw [mask64]; omega) rfl
  onorm
  rw [mask64]
  rw [ite_eq_right (by omega)]
  refine skipProfile (sz.trans size) sp (by omega) (by omega)

/-- If the profile passes the storage gate, the two code probes
must match and any code size read by the EVM must fit a word. There
is no code premise on a profile outside the era or already retired. -/
def PresentWhenAdmitted (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  let p := evmProfile s b id
  Gate s b id → ProfileMatches b p ∧ (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256 ∧
    (Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)

theorem active (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = activeSelector) (gas : 41000 ≤ b.gasLeft)
    (present : PresentWhenAdmitted s b (cdw s 4)) :
    let w := sto b s.currentTarget
    let id := cdw s 4
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = boolWord (if w (mapSlot id 5) % 2^64 = w 0 % 2^64 ∧ w (mapSlot id 6) % 256 = 0
        then 1 else 0) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  dsimp only
  refine readView (k := 159) (cost := 88) (f := t_049a_c159) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  let g := b.gasLeft - (88+74) - 91
  rw [show b.gasLeft - (88+74) = g+91 by unfold g; omega]
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeWord fork lo hi (by decide))
  fwalk 2
  by_cases gate : Gate s b (cdw s 4)
  · obtain ⟨matched,adapter,dep⟩ := present gate
    have room : Room startMem 128 (192+32) := { startRoom with high := by decide }
    obtain ⟨u,m,h,left,_,size,sp,_,call⟩ := Live.active (G := g) (δ := 0)
      (S := [Nat.toB256 activeSelector]) (tag := Nat.toB256 1162) fork room
      (by rw [startSize]) (by rw [startSize]) (by decide) (by rw [startSize])
      (by rw [startSize]; decide) (by decide) (by decide) gate matched adapter dep
      (by decide) (by unfold g; omega)
    rw [ite_eq_left ⟨gate.admitted,gate.unretired⟩]
    fby rx_callRet rfl call
    rw [startSize] at size
    refine returnBool (j := 55) rfl (by decide) sp (.inr ⟨rfl,size⟩) (by decide) ?_
    unfold g at left
    omega
  have room : Room startMem 128 32 := { startRoom with high := by decide }
  obtain ⟨_,⟨u,m,h,left,size,sp,rfl⟩,call⟩ := inactive (G := g)
    (sel := Nat.toB256 activeSelector) (tag := Nat.toB256 1162) fork room startSize gate
    (by unfold g; omega)
  rw [ite_eq_right (fun h => gate ⟨h.1,h.2⟩)]
  fby rx_callRet rfl call
  refine returnBool (j := 55) rfl (by decide) sp (.inl ⟨rfl,size⟩) (by decide) ?_
  unfold g at left
  omega

end Blanc.Lift.FlatSafeOwner.Views
