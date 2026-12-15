import FlatV.HookSlice

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b d : Devm} {M : Mem} {G base len i cursor last nonce : Nat}
    {tag : B256} {S : List B256}

def headers (i cursor last nonce len base : Nat) (tag : B256) (S : List B256) :=
  Nat.toB256 i :: Nat.toB256 cursor :: Nat.toB256 last :: Nat.toB256 nonce ::
    Nat.toB256 len :: Nat.toB256 base :: tag :: S

private theorem next {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_0700_c7 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_0737_c7 (.done (.returned d)) := by
  ow at p
  obr p with ok
  exact ⟨eqCheck_ne_zero ok,_,p⟩

private theorem mode {owner : B256} (small : len < 2^64) (bound : base < 2^66)
    (width : cursor < 2^256) (fit : i+64 < len)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (i+64) :: Nat.toB256 len :: Nat.toB256 base ::
      owner :: headers i cursor last nonce len base tag S) M G) t_069d_c37 (.done (.returned d))) :
    cdw s (base+(i+64)) / 2^248 = 0 ∧ cdw s (base+(i+32)) = cursor ∧
    ∃ g, SFunc.RunCut prog s [] (St b (owner :: headers i cursor last nonce len base tag S) M g)
      t_0737_c7 (.done (.returned d)) := by
  unfold headers at p ⊢
  ow at p
  obrto p with good
  swap
  · exact (good (next p).1).elim
  onorm at good
  have valid : cdw s (base+(i+64)) / 2^248 = 0 := by
    have mask (x : Nat) :
        115339776388732929035197660848497720713218148788040405586178452820382218977280 &&& x =
          x / 2^248 % 2^8 * 2^248 := by rw [Nat.and_comm]; exact and_mask x 8 248
    rw [mask] at good
    have high := cdw_lt s (base+(i+64))
    omega
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=31) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,_⟩ := region (left:=32+i) (right:=64+i) (by omega) (by omega) (by omega) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=35) (by decide) rfl p
  rw [show 64+i-(32+i) = 32 by omega,Nat.add_comm 32 i] at a
  obtain ⟨_,rfl⟩ := loadWord a
  ow at p
  obr p with pass
  have high := cdw_lt s (base+(i+32))
  onorm at pass
  exact ⟨valid,by omega,_,p⟩

theorem header (small : len < 2^64) (bound : base < 2^66)
    (width : cursor < 2^256) (idx : i < 2^64)
    (p : SFunc.RunCut prog s [] (St b (headers i cursor last nonce len base tag S) M G)
      t_0657_c37 (.done (.returned d))) :
    i+65 ≤ len ∧ cdw s (base+i) < 2^160 ∧
    cdw s (base+(i+64)) / 2^248 = 0 ∧ cdw s (base+(i+32)) = cursor ∧
    ∃ g, SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s (base+i)) ::
      headers i cursor last nonce len base tag S) M g) t_0737_c7 (.done (.returned d)) := by
  unfold headers at p ⊢
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=31) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,_⟩ := region (left:=i) (right:=32+i) (by omega) (by omega) (by omega) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=51) (by decide) rfl p
  obtain ⟨_,rfl,address⟩ := readOwner (base:=base+i) (by omega) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obr p with enough
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at enough p
  rw [Nat.add_comm 64 i] at p
  have fit : i+64 < len := by omega
  exact ⟨fit,address,mode small bound width fit p⟩

end Blanc.Lift.FlatTransactionGuard.Hook
