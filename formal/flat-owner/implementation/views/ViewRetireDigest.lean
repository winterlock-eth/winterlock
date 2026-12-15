import FlatV.ViewDigest
import FlatV.ViewDigestArgs
import FlatV.BuildState

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start : Nat}
  {tag : B256} {S : List B256}

private theorem retireCall (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 224) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (actor : cdw s 4 < 2^128) (same : b.state = before.state)
    (stack : S.length ≤ 14) (gas : 49000 ≤ G) (spent : start ≤ G+11000) :
    Reaches prog s (St b (Nat.toB256 2106 :: Nat.toB256 224 :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 3 :: Nat.toB256 1826 :: Nat.toB256 0 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 126 t_0722_c5)
      (GrantOut before S start 50000 1216 0 10000) := by
  obtain ⟨_,⟨e,offset,u,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    Views.digestBody (f:=128) (n:=64) (z:=cdw s 4) (op:=3) (tag := Nat.toB256 1826) (G := G-8)
      (S := Nat.toB256 0 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S)
      fork size wf fp (by decide) (by decide) (by omega) (by decide) (by decide)
      actor same (by wroom) (by omega)
  refine ⟨_,⟨e,offset,u,m,word,g-21,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-21+21 by omega]
  owalk 6
  rw [show g-21+21-21 = g-21 by omega]
  exact rx_ret

private theorem retireRun (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 96) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (actor : cdw s 4 < 2^128) (stack : S.length ≤ 14) (gas : 60000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0a5c_c73 (GrantOut b S G 50000 1216 0 10000) := by
  have push := fork.rules_push0
  fpay 6
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 5
  fwrite 0 memsz 96 fee 3
  fwalk 4
  fwrite 32 memsz 96 fee 3
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 96) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 5
  fwrite 0 memsz 96 fee 3
  fwalk 2
  fwrite 32 memsz 96 fee 3
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 96) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 1
  fby rx_mloadN (i' := 64) (v := Nat.toB256 128) (n := 96)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact fp) (by wroom)
  fwalk 6
  fwrite 160 memsz 96 fee 12
  fwalk 9
  fwrite 192 memsz 192 fee 6
  fwalk 9
  refine retireCall fork ?_ (by mem_disch) ?_ actor ((row_state ..).trans (row_state ..))
    stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

def retireDigestSelector : Nat := 0x632195b1

theorem retireDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 68 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (group : cdw s 36 < 2^64)
    (sel : cdw s 0 / 2^224 = retireDigestSelector) (gas : 61000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (retirementHash s (words s b 1)
        (lookupData (words s b) (cdw s 4)).stamp (oldEpoch (words s b) (cdw s 36)))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 169) (cost := 90) (f := t_037a_c169) image fresh fork value
    (by omega) hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  refine Reaches.pay 249 (by omega) fun g _ => ?_
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (retireArgs fork (by decide) lo hi actor group)
  fwalk 2
  obtain ⟨_,⟨e,offset,v,m,word,h,paid,_,sz,wm,fm,rfl⟩,run⟩ :=
    retireRun (G:=g) (b:=b) (S:=[Nat.toB256 retireDigestSelector]) (tag:=Nat.toB256 493)
      fork startSize startRoom.wf startRoom.free actor (by decide) (by omega)
  obtain ⟨exactWord,_,_⟩ := digest_bytes (n:=0) fork
    { startRoom with high := by decide } actor group
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have := (List.cons.inj exactWord).1
  subst word
  fby rx_callRet rfl run
  exact returnDigest wm sz fm (by omega) (by omega) (by omega) (by decide) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
