import FlatV.HookReply
import FlatV.PreviewGate
import FlatV.FrameSkip

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {s : Sevm} {b d u : Devm} {M : Mem} {f n G cap : Nat} {tag : B256} {S : List B256}
    {live : Bundle.Live} {cfg : Input} {lane id nonce size base owner : B256}

private theorem test {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_0a74_c10 (.done (.returned d))) : x = 0 := by
  ow at p
  obr p with good
  exact eqCheck_ne_zero good

private theorem finish {loc len ptr : B256}
    (fork : CoveredFork s.benvStat.fork) (sound : Internal cap)
    (small : cfg.size < 2^64) (bound : cfg.base < 2^68) (span : cfg.base + cfg.size ≤ s.data.length)
    (room : Room M f (workspace+n))
    (run : SFunc.Run prog s (St b (inputs cfg ++ Nat.toB256 2674 :: loc :: len :: ptr :: lane ::
      id :: nonce :: size :: base :: owner :: tag :: S) M G) t_03ad_c19 (.returned u))
    (p : SFunc.RunCut prog s [] u t_0a72_c9 (.done (.returned d))) :
    Guard.preview (permissions s b) cap cfg.profile cfg.stamp (s.data.sliceD cfg.base cfg.size 0) = some true ∧
    d.state = b.state ∧ ∃ j, Room d.memory j n := by
  obtain ⟨ys,stack,arity⟩ := run.entry_stack_below _root_.id cert_check fork (k:=19) rfl rfl
    (ρ:=Nat.toB256 2674) (R:=loc :: len :: ptr :: lane :: id :: nonce :: size :: base :: owner :: tag :: S)
    (X:=inputs cfg ++ [Nat.toB256 2674]) rfl
    (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp arity
  rw [St.self (show u.stack = v :: loc :: len :: ptr :: lane :: id :: nonce :: size :: base ::
    owner :: tag :: S from stack) (rfl : u.memory = u.memory)] at p
  ow at p
  obr p with good
  have ok : Good u := ⟨v,_,stack,eqCheck_eq_zero (eqCheck_ne_zero good)⟩
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact sound (d:=u) (cfg:=cfg) fork small bound span room ok run

theorem approve {len ptr : Nat} (fork : CoveredFork s.benvStat.fork) (sound : Internal cap)
    (small : len < 2^64) (bound : ptr < 2^68) (span : ptr+len ≤ s.data.length)
    (record : Record M f (workspace+n) live.profile live.stamp)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 0 :: Nat.toB256 len ::
      Nat.toB256 ptr :: lane :: id :: nonce :: size :: base :: owner :: tag :: S) M G)
      t_0a4f_c9 (.done (.returned d))) :
    live.stamp ≠ 0 ∧
    Guard.preview (permissions s b) cap live.profile live.stamp (s.data.sliceD ptr len 0) = some true ∧
    d.state = b.state ∧ ∃ j, Room d.memory j n := by
  obtain ⟨⟨wf,fp,_,hi⟩,key,profile,digest⟩ := record
  unfold mword at key profile digest
  ow at p
  obrto p with good
  swap
  · exact (good (test p)).elim
  have nonzero := eqCheck_eq_zero good
  onorm at nonzero
  rw [digest] at nonzero
  refine ⟨fun eq => nonzero (by rw [eq]; rfl),?_⟩
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=19) (by decide) rfl p
  onorm at a
  simp only [read_snd,read_extend,key] at a
  onorm at a
  simp only [List.set,profile,digest] at a
  have start : Room ((((M.extend (f+32) 32).extend f 32).extend (f+128) 32).extend (f+32) 32)
      (f+320) (workspace+n) := ⟨by mem_disch,by simp only [read_extend]; exact fp,by omega,hi⟩
  have result := finish (loc:=Nat.toB256 f) (len:=Nat.toB256 len) (ptr:=Nat.toB256 ptr)
    (lane:=lane) (id:=id) (nonce:=nonce) (size:=size) (base:=base) (owner:=owner) (tag:=tag)
    (S:=S) (cfg:=⟨len,ptr,live.stamp,live.profile⟩) fork sound small bound span start a p
  exact result

end Blanc.Lift.FlatTransactionGuard.Hook.Row
