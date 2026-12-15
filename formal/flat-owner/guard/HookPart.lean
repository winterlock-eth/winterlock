import FlatV.HookHeader
import FlatV.FrameSkip

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b d : Devm} {M : Mem} {G base len i cursor last nonce owner size : Nat}
    {tag : B256} {S : List B256}

/-- An actual invocation of _count on the indicated calldata region. -/
def Invoked (s : Sevm) (before after : Devm) (mem : Mem) (nonce owner base len : Nat) :=
  ∃ (gas : Nat) (tail : List B256),
    SFunc.Run prog s (St before (Nat.toB256 nonce :: Nat.toB256 len :: Nat.toB256 base ::
      Nat.toB256 owner :: Nat.toB256 1935 :: tail) mem gas) t_08a3_c36 (.returned after)

private theorem capture (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (Bytes.toB256 [0x08,0xa3] :: Nat.toB256 nonce ::
      Nat.toB256 size :: Nat.toB256 base :: Nat.toB256 owner :: Nat.toB256 1935 :: S) M G)
      (.callNext 36 t_078f_c7) (.done (.returned d))) :
    ∃ u, Invoked s b u M nonce owner base size ∧
    SFunc.RunCut prog s [] (St u S u.memory u.gasLeft) t_078f_c7 (.done (.returned d)) := by
  obtain ⟨_,u,a,p⟩ := enter (k:=36) (by decide) rfl p
  obtain ⟨ys,stack,arity⟩ := a.entry_stack_below id cert_check fork (k:=36) rfl rfl
    (ρ:=Nat.toB256 1935) (R:=S)
    (X:=[Nat.toB256 nonce,Nat.toB256 size,Nat.toB256 base,Nat.toB256 owner,Nat.toB256 1935])
    rfl (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))
  change ys.length = 0 at arity
  obtain rfl := List.length_eq_zero_iff.mp arity
  refine ⟨u,⟨_,_,a⟩,?_⟩
  rwa [← St.self (show u.stack = S from stack) rfl]

private theorem back
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 size :: Nat.toB256 owner ::
      headers i (cursor+32) last nonce len base tag S) M G) t_078f_c7 (.done (.returned d))) :
    ∃ g, SFunc.RunCut prog s [] (St b (headers (i+65) (cursor+32+size) last nonce len base tag S) M g)
      t_064e_c37 (.done (.returned d)) := by
  unfold headers at p ⊢
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  exact ⟨_,p⟩

private theorem invoke (fork : CoveredFork s.benvStat.fork)
    (small : len < 2^64) (stop : cursor+32 ≤ len) (width : size < 2^256)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 size :: Nat.toB256 0 :: Nat.toB256 owner ::
      headers i cursor last nonce len base tag S) M G) t_075c_c7 (.done (.returned d))) :
    cursor+32+size ≤ len ∧ ∃ u, Invoked s b u M nonce owner (base+(cursor+32)) size ∧
    ∃ g, SFunc.RunCut prog s [] (St u (headers (i+65) (cursor+32+size) last nonce len base tag S)
      u.memory g) t_064e_c37 (.done (.returned d)) := by
  unfold headers at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,endLt⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=31) (by decide) rfl p
  onorm at a endLt
  obtain ⟨_,rfl,_,enough⟩ := region (left:=cursor+32) (right:=cursor+32+size) (len:=len)
    (by omega) endLt (by omega) a
  rw [Nat.add_sub_cancel_left] at p
  ow at p
  obtain ⟨u,checked,p⟩ := capture (nonce:=nonce) (owner:=owner) fork p
  obtain ⟨_,p⟩ := back (size:=size) (cursor:=cursor) (i:=i) p
  exact ⟨enough,u,checked,_,p⟩

theorem part (fork : CoveredFork s.benvStat.fork)
    (small : len < 2^64) (bound : base < 2^66) (width : cursor ≤ len)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 owner :: headers i cursor last nonce len base tag S)
      M G) t_0737_c7 (.done (.returned d))) :
    let n := cdw s (base+cursor)
    cursor+32+n ≤ len ∧ ∃ u, Invoked s b u M nonce owner (base+(cursor+32)) n ∧
    ∃ g, SFunc.RunCut prog s [] (St u (headers (i+65) (cursor+32+n) last nonce len base tag S)
      u.memory g) t_064e_c37 (.done (.returned d)) := by
  unfold headers at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=31) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,stop⟩ := region (left:=cursor) (right:=32+cursor) (len:=len)
    (by omega) (by omega) (by omega) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=35) (by decide) rfl p
  rw [Nat.add_sub_cancel] at a
  obtain ⟨_,rfl⟩ := loadWord a
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : base+cursor < 2^256)] at p
  exact invoke fork small (by omega) (cdw_lt ..) p

end Blanc.Lift.FlatTransactionGuard.Hook
