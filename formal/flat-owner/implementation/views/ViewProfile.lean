import FlatV.ViewProfileEncode

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G id : Nat} {tag : B256}

def profileSelector : Nat := 0x264ce8ef

private theorem finishProfile {p : Profile} (size : M.size = 512)
    (room : Room M 512 192) (fields : Config.ProfileAt M 320 p) (gas : 280 ≤ G) :
    Reaches prog s (St b [Nat.toB256 320,tag] M G) t_0335_c77 (Returns (abiProfile p)) := by
  obtain ⟨m,enc,sz,free,bytes⟩ := encodeProfile (s := s) (b := b) (G := G-245) (tag := tag)
    room.wf size room.free fields
  rw [show G = G-245+245 by omega]
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size rfl (by decide) room.free (by wroom)
  fwalk 4
  fby rx_callRet rfl enc
  fpay 20
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz rfl (by decide) free (by wroom)
  fwalk 4
  exact returnBytes (p := 512) (n := 192) rfl rfl sz rfl le_rfl bytes

local macro "storeField " i:num ", " n:num ", " c:num ", " sz:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $i) (n := $n) (c := $c) rfl
    (by simp only [Mem.size_write_word_at,($sz)] <;> decide) rfl rfl)

private theorem fetchProfile {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 320) (space : Room M 320 (192+192)) (gas : 13200 ≤ G)
    (tail : ∀ (u : Devm) g, 280 ≤ g →
      Reaches prog s (St u [Nat.toB256 320,tag] (profileBuffer s b M 320 id) g) t_0335_c77 P) :
    Reaches prog s (St b [Nat.toB256 (mapSlot id 4), Nat.toB256 32, Nat.toB256 4, Nat.toB256 64,
      Nat.toB256 821,tag] M G) (tailAt 59 t_028d_c176) P := by
  unfold profileBuffer at tail
  generalize mapSlot id 4 = slot at tail ⊢
  simp only [tailAt,t_028d_c176]
  fpay 30
  fwalk 1
  fby rx_mloadN (i' := 64) rfl size rfl (by decide) space.free (by wroom)
  fwalk 4
  storeField 64, 320, 3, size
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 35
  fwalk 5
  storeField 320, 320, 6, size
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  storeField 352, 352, 6, size
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 45
  fwalk 9
  storeField 384, 384, 6, size
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  storeField 416, 416, 6, size
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  storeField 448, 448, 6, size
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 7
  storeField 480, 480, 6, size
  fwalk 1
  fby rx_jump (j := 77) (g := t_0335_c77) rfl
  onorm
  refine tail _ _ (by omega)

private theorem readProfile (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 320) (space : Room M 320 (192+192)) (gas : 13200 ≤ G) :
    Reaches prog s (St b [Nat.toB256 (mapSlot id 4), Nat.toB256 32, Nat.toB256 4, Nat.toB256 64,
      Nat.toB256 821,tag] M G) (tailAt 59 t_028d_c176) (Returns (abiProfile (evmProfile s b id))) := by
  refine fetchProfile fork size space gas fun _ _ left => ?_
  obtain ⟨room,_,fields⟩ := profileFrame s b id space
  have sz : (profileBuffer s b M 320 id).size = 512 := by
    rw [profileSize (δ:=0) _ _ _ (by decide) (by decide) (by omega) (by omega),size]; rfl
  exact finishProfile sz room fields left

private theorem allocateProfile (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (size : M.size = 96) (free : mword M 64 = Nat.toB256 128) (gas : 13500 ≤ G) :
    Reaches prog s (St b [Nat.toB256 id,Nat.toB256 821,tag] M G) t_028d_c176
      (Returns (abiProfile (evmProfile s b id))) := by
  have push := fork.rules_push0
  fpay 250
  fwalk 3
  fby rx_mloadN (i' := 64) rfl size rfl (by decide) free (by wroom)
  fwalk 4
  storeField 64, 96, 3, size
  fwalk 3
  storeField 128, 96, 9, size
  fwalk 5
  storeField 160, 160, 6, size
  fwalk 5
  storeField 192, 192, 6, size
  fwalk 5
  storeField 224, 224, 6, size
  fwalk 5
  storeField 256, 256, 6, size
  fwalk 6
  storeField 288, 288, 6, size
  fwalk 4
  storeField 0, 320, 3, size
  fwalk 4
  storeField 32, 320, 3, size
  fwalk 4
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 320) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl (by decide) rfl
    (scratchHash _ id 4) (by wroom)
  refine readProfile fork (by simp only [Mem.size_write_word_at,size]; decide)
    ⟨by mem_disch,?_,by decide,by decide⟩ (by omega)
  onorm
  mem_simp

/-- Read the six profile fields even when the profile is inactive. -/
theorem profileOf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = profileSelector) (gas : 13800 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = abiProfile (evmProfile s b (cdw s 4)) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 176) (cost := 112) (f := t_027f_c176) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  fpay 80
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeWord fork lo hi (by decide))
  refine allocateProfile fork startRoom.wf startSize startRoom.free (by omega)

end Blanc.Lift.FlatSafeOwner.Views
