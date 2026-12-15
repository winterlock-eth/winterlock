import FlatV.ViewDigest
import FlatV.ViewDigestArgs
import FlatV.ConfigDigest
import FlatV.BuildState

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {M : Mem} {G start id : Nat}
    {tag : B256} {S : List B256}

private theorem configureCall (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 224) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (actor : cdw s 4 < 2^128) (same : u.state = b.state)
    (stack : S.length ≤ 16) (gas : 49000 ≤ G) (spent : start ≤ G+1000) :
    Reaches prog s (St u (Nat.toB256 2064 :: Nat.toB256 224 :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 0 :: Nat.toB256 1922 :: Nat.toB256 0 :: Nat.toB256 (cdw s 68) ::
      Nat.toB256 id :: Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 123 t_0782_c5)
      (GrantOut b S start 40000 1216 0 10000) := by
  obtain ⟨_,⟨e,offset,v,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    Views.digestBody (f:=128) (n:=64) (z:=cdw s 4) (op:=0) (tag:=Nat.toB256 1922)
      (G:=G-8)
      (S:=Nat.toB256 0 :: Nat.toB256 (cdw s 68) :: Nat.toB256 id :: Nat.toB256 (cdw s 4) :: tag :: S)
      fork size wf fp (by decide) (by decide) (by omega) (by decide) (by decide)
      actor same (by wroom) (by omega)
  refine ⟨_,⟨e,offset,v,m,word,g-23,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-23+23 by omega]
  owalk 7
  rw [Nat.add_sub_cancel]
  exact rx_ret

private theorem configureRun (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 96) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (actor : cdw s 4 < 2^128) (same : u.state = b.state)
    (stack : S.length ≤ 16) (gas : 50000 ≤ G) :
    Reaches prog s (St u (Nat.toB256 (cdw s 68) :: Nat.toB256 id ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fba_c63 (GrantOut b S G 40000 1216 0 10000) := by
  have push := fork.rules_push0
  fpay 200
  fwalk 8
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 8
  fby rx_mstoreN (i' := 160) (c := 12) rfl size rfl rfl
  fwalk 5
  fby rx_mstoreN (i' := 192) (n := 192) (c := 6) rfl
    (by rw [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 3
  refine configureCall fork ?_ (by mem_disch) ?_ actor same stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

def configureDigestSelector : Nat := 0xa47a97f7

theorem configureDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 100 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (flag : cdw s 68 ≤ 1)
    (sel : cdw s 0 / 2^224 = configureDigestSelector) (gas : 51000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Config.configHashWith s (words s b) (cdw s 36) (cdw s 68))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 163) (cost := 111) (f := t_0455_c163) image fresh fork value
    (by omega) hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  refine Reaches.pay 267 (by omega) fun g _ => ?_
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (configureArgs fork (by decide) lo hi actor flag)
  fwalk 2
  obtain ⟨_,⟨e,offset,v,m,word,h,paid,_,sz,wm,fm,rfl⟩,run⟩ :=
    configureRun (G:=g) (b:=b) (S:=[Nat.toB256 configureDigestSelector]) (tag:=Nat.toB256 482)
      (u:=b) (id:=cdw s 36) fork startSize startRoom.wf startRoom.free actor rfl (by decide) (by omega)
  obtain ⟨exactWord,_,_,_⟩ := Config.digestWith (u:=0) fork
    { startRoom with high := by decide } actor flag
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have := (List.cons.inj exactWord).1
  subst word
  fby rx_callRet rfl run
  exact returnDigest wm sz fm (by omega) (by omega) (by omega) (by decide) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
