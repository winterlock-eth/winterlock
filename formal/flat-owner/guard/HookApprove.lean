import FlatV.HookConfig
import FlatV.HookRoot
import FlatV.PreviewGate
import FlatV.FrameSkip

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {s : Sevm} {b d u : Devm} {M : Mem} {f n G cap : Nat} {tag : B256} {S : List B256}
    {live : Bundle.Live} {cfg : Input} {lane id nonce size base owner : B256}

private theorem finish {root loc len ptr : B256}
    (fork : CoveredFork s.benvStat.fork) (sound : Internal cap)
    (small : cfg.size < 2^64) (bound : cfg.base < 2^68) (span : cfg.base + cfg.size ≤ s.data.length)
    (room : Room M f (workspace+n))
    (run : SFunc.Run prog s (St b (inputs cfg ++ Nat.toB256 3319 :: root :: loc :: len :: ptr :: lane ::
      id :: nonce :: size :: base :: owner :: tag :: S) M G) t_0484_c20 (.returned u))
    (p : SFunc.RunCut prog s [] u t_0cf7_c11 (.done (.returned d))) :
    Guard.preview (permissions s b) cap cfg.profile cfg.root (s.data.sliceD cfg.base cfg.size 0) = some true ∧
    d.state = b.state ∧ ∃ j, Room d.memory j n := by
  obtain ⟨ys,stack,arity⟩ := run.entry_stack_below _root_.id cert_check fork (k:=20) rfl rfl
    (ρ:=Nat.toB256 3319) (R:=root :: loc :: len :: ptr :: lane :: id :: nonce :: size :: base :: owner :: tag :: S)
    (X:=inputs cfg ++ [Nat.toB256 3319]) rfl
    (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp arity
  rw [St.self (show u.stack = v :: root :: loc :: len :: ptr :: lane :: id :: nonce :: size :: base ::
    owner :: tag :: S from stack) (rfl : u.memory = u.memory)] at p
  ow at p
  obr p with good
  have ok : Good u := ⟨v,_,stack,good⟩
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact sound (d:=u) (cfg:=cfg) fork small bound span room ok run

private theorem useRoot {len ptr j : Nat} {profile root : Guard.Word}
    (fork : CoveredFork s.benvStat.fork) (sound : Internal cap)
    (small : len < 2^64) (bound : ptr < 2^68) (span : ptr+len ≤ s.data.length)
    (room : Room M j (workspace+n)) (high : f+320 ≤ j)
    (key : mword M f = Nat.toB256 (f+128)) (word : mword M (f+128) = Nat.toB256 profile.val)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 root.val :: Nat.toB256 0 :: Nat.toB256 f ::
      Nat.toB256 len :: Nat.toB256 ptr :: lane :: id :: nonce :: size :: base :: owner :: tag :: S) M G)
      t_0ce5_c11 (.done (.returned d))) :
    Guard.preview (permissions s b) cap profile root (s.data.sliceD ptr len 0) = some true ∧
    d.state = b.state ∧ ∃ q, Room d.memory q n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold mword at key word
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=20) (by decide) rfl p
  onorm at a
  simp only [read_snd,read_extend,key] at a
  onorm at a
  simp only [List.set,word] at a
  have start : Room ((M.extend f 32).extend (f+128) 32)
      j (workspace+n) := ⟨by mem_disch,by simp only [read_extend]; exact fp,lo,hi⟩
  exact finish (root:=Nat.toB256 root.val) (loc:=Nat.toB256 f) (len:=Nat.toB256 len) (ptr:=Nat.toB256 ptr)
    (lane:=lane) (id:=id) (nonce:=nonce) (size:=size) (base:=base) (owner:=owner) (tag:=tag)
    (S:=S) (cfg:=⟨len,ptr,root,profile⟩) fork sound small bound span start a p

theorem approve {len ptr personal row : Nat} (fork : CoveredFork s.benvStat.fork) (sound : Internal cap)
    (fixed : cap = limit) (addr : personal < 2^160) (index : row < 2^128)
    (answer : cap ≠ 0 → RootAnswer s b personal row live)
    (small : len < 2^64) (bound : ptr < 2^68) (span : ptr+len ≤ s.data.length)
    (low : 128 ≤ f) (record : Record M f (32+(workspace+n)) live.profile live.stamp)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 0 :: Nat.toB256 len ::
      Nat.toB256 ptr :: lane :: Nat.toB256 row :: nonce :: size :: base :: Nat.toB256 personal :: tag :: S) M G)
      t_0bd9_c10 (.done (.returned d))) :
    live.stamp ≠ 0 ∧
    Guard.preview (permissions s b) cap live.profile live.root (s.data.sliceD ptr len 0) = some true ∧
    Bundle.StableFrame b d ∧ ∃ j, Room d.memory j n := by
  have hS := fork.shanghaiOnwards
  obtain ⟨⟨wf,fp,_,hi⟩,key,profile,digest⟩ := record
  unfold mword at digest
  ow at p
  obr p with good
  refine ⟨fun eq => good ?_,?_⟩
  · rw [eq] at digest
    onorm at digest ⊢
    rw [digest]
    rfl
  onorm at p
  ow at p
  obr p with mode
  · have active : cap ≠ 0 := by
      intro h
      have nz : Nat.toB256 limit ≠ 0 := eqCheck_eq_zero mode
      exact nz (by rw [← fixed,h]; rfl)
    obtain ⟨u,m,_,st,left,kept,p⟩ := callRoot (live:=live) (M:=(M.read (f+32) 32).2) (f:=f+320)
      (n:=workspace+n) fork addr index (by unfold workspace; omega) (answer active) ⟨by mem_disch,fp,by omega,hi⟩ p
    have lookup : mword m f = Nat.toB256 (f+128) := (kept f low (by omega)).trans key
    have pr : mword m (f+128) = Nat.toB256 live.profile.val :=
      (kept (f+128) (by omega) (by omega)).trans profile
    obtain ⟨checked,same,space⟩ := useRoot (root:=live.root) (profile:=live.profile)
      fork sound small bound span left (by omega) lookup pr p
    rw [samePermissions s st.stor] at checked
    exact ⟨checked,st.trans (.of_state same),space⟩
  · have zero : cap = 0 := by
      have eq : Nat.toB256 limit = 0 := eqCheck_ne_zero mode
      have eq' := congrArg B256.toNat eq
      rw [B256.toNat_toB256_of_lt (by decide : limit < 2^256)] at eq'
      exact fixed.trans eq'
    obtain ⟨_,p⟩ := ric_dest p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_push step
    obtain ⟨checked,same,space⟩ := useRoot (root:=0) (profile:=live.profile) (n:=n)
      (j:=f+320) (f:=f) (M:=(M.read (f+32) 32).2) fork sound small bound span
      ⟨by mem_disch,fp,by omega,by omega⟩ le_rfl key profile p
    rw [zero,Guard.current_iff] at checked ⊢
    exact ⟨checked,.of_state same,space⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Row
