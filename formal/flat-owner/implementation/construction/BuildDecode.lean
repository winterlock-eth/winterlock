import FlatV.InitDecode
import OwnerEvm.Fwd

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag impl : B256}
    {S : List B256} {p : Profile}

private theorem addrRun {i x : B256} {off n : Nat}
    (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 12)
    (hi : i.toNat = off) (size : M.size = n) (align : n % 32 = 0)
    (inside : off+32 ≤ n) (word : mword M off = x) (small : x.toNat < 2^160) :
    SFunc.RunExact cert.prog s (St b (i :: tag :: S) M (G+64)) t_0a27_c10
      (.returned (St b (x :: S) M G)) := by
  have shifts := fork.rules_shifts
  owalk 2
  refine rx_mloadN hi size align inside word (by wroom) ?_
  owalk 10
  refine rx_branchTo_succ (j := 6) ?_ rfl ?_
  · simp only [Nat.reducePow] at small
    rw [← toB256_toNat x]
    change B256.eqCheck (Nat.toB256 x.toNat) (Nat.toB256 x.toNat &&& Nat.toB256 (2^160 - 1)) ≠ 0
    onorm
    exact id
  owalk 4
  exact rx_ret

private theorem boolRun {i : B256} {x : Bool}
    (len : S.length ≤ 12) (hi : i.toNat = 320) (size : M.size = 544)
    (word : mword M 320 = Nat.toB256 (if x then 1 else 0)) :
    SFunc.RunExact cert.prog s (St b (i :: tag :: S) M (G+52)) t_0a42_c11
      (.returned (St b (Nat.toB256 (if x then 1 else 0) :: S) M G)) := by
  owalk 2
  refine rx_mloadN hi size (by decide) (by decide) word (by wroom) ?_
  owalk 6
  refine rx_branchTo_succ (j := 6) (by cases x <;> decide) rfl ?_
  owalk 4
  exact rx_ret

private theorem signedLT {f : SFunc} {o : Outcome} {x y : B256} (len : S.length < 1024)
    (tail : SFunc.RunExact cert.prog s (St b (B256.sltCheck x y :: S) M G) f o) :
    SFunc.RunExact cert.prog s (St b (x :: y :: S) M (G+3)) (.next (.reg .slt) f) o :=
  rx_binary (fn := B256.sltCheck) (c := 3) (by decide) (fun _ => rfl) rfl len tail

private def decoded (M : Mem) (p : Profile) :=
  let m := M.write 64 (Nat.toB256 576).toBytes
  let m := m.write 384 (Nat.toB256 p.adapter).toBytes
  let m := m.write 416 (Nat.toB256 p.runtime).toBytes
  let m := m.write 448 (Nat.toB256 p.dependency).toBytes
  let m := m.write 480 (Nat.toB256 p.dependencyRuntime).toBytes
  let m := m.write 512 (Nat.toB256 p.parameters).toBytes
  m.write 544 (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes

private theorem walk_decode (fork : CoveredFork s.benvStat.fork)
    (abi : Abi M impl p pk) (size : M.size = 384) (lo : impl.toNat < 2^160)
    (adapter : p.adapter < 2^160) (dep : p.dependency < 2^160) :
    SFunc.RunExact cert.prog s (St b [Nat.toB256 128, Nat.toB256 384, tag] M (G+665))
      t_0a51_c7 (.returned (St b [Nat.toB256 pk, Nat.toB256 384, impl] (decoded M p) G)) := by
  have shifts := fork.rules_shifts
  have zero := fork.rules_push0
  have wf := abi.wf
  owalk 9
  refine signedLT (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (addrRun fork (by wroom) rfl size (by decide) (by decide) abi.implementation lo) ?_
  owalk 5
  refine rx_not rfl (by wroom) ?_
  owalk 2
  refine signedLT (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 3
  refine rx_mloadN rfl size (by decide) (by decide) abi.free (by wroom) ?_
  owalk 16
  refine rx_bs (by decide) ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (c := 3) (M' := M.write 64 (Nat.toB256 576).toBytes)
    rfl size rfl rfl ?_
  owalk 5
  refine rx_callRet rfl (addrRun (x := Nat.toB256 p.adapter) (off := 160) (n := 384)
    fork (by wroom) rfl (by rw [Mem.size_write_word_at,size]; rfl) (by decide) (by decide) ?_ ?_) ?_
  · unfold mword; mem_simp; exact abi.adapter
  · rw [toNat_toB256',Nat.mod_eq_of_lt abi.adapterWord]; exact adapter
  owalk 2
  refine rx_mstoreN (i' := 384) (n := 384) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.runtime) (i' := 192) (n := 416)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact abi.runtime) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 416) (n := 416) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_callRet rfl (addrRun (x := Nat.toB256 p.dependency) (off := 224) (n := 448)
    fork (by wroom) rfl (by simp only [Mem.size_write_word_at,size]; decide)
    (by decide) (by decide) ?_ ?_) ?_
  · unfold mword; mem_simp; exact abi.dependency
  · rw [toNat_toB256',Nat.mod_eq_of_lt abi.dependencyWord]; exact dep
  owalk 4
  refine rx_mstoreN (i' := 448) (n := 448) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 p.dependencyRuntime) (i' := 256) (n := 480)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact abi.dependencyRuntime) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 480) (n := 480) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.parameters) (i' := 288) (n := 512)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact abi.parameters) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 512) (n := 512) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_callRet rfl (boolRun (x := p.oneTime) (by wroom) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) ?_) ?_
  · unfold mword; mem_simp; exact abi.oneTime
  owalk 4
  refine rx_mstoreN (i' := 544) (n := 544) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_mloadN (v := Nat.toB256 pk) (i' := 352) (n := 576)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact abi.key) (by wroom) ?_
  owalk 10
  exact rx_ret

/-- The constructor decoder accepts the exact eight words copied by its prologue,
validates both addresses and the flag, and allocates one profile. -/
theorem build_decode (fork : CoveredFork s.benvStat.fork)
    (abi : Abi M impl p pk) (size : M.size = 384) (lo : impl.toNat < 2^160)
    (adapter : p.adapter < 2^160) (dep : p.dependency < 2^160) (gas : G ≥ 2000) :
    ∃ m gas, gas ≥ G - 2000 ∧ m.size = 576 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 576 ∧
      FlatSafeOwner.Config.ProfileAt m 384 p ∧
      SFunc.RunExact cert.prog s (St b [Nat.toB256 128, Nat.toB256 384, tag] M G)
        t_0a51_c7 (.returned (St b [Nat.toB256 pk, Nat.toB256 384, impl] m gas)) := by
  have wf := abi.wf
  refine ⟨decoded M p,G-665,by omega,?_,?_,?_,⟨by decide,?_,?_,?_,?_,?_,?_,adapter,dep⟩,?run⟩
  · simp only [decoded,Mem.size_write_word_at,size]; decide
  · unfold decoded; mem_disch
  case run =>
    have h := walk_decode (G := G-665) (b := b) (tag := tag) fork abi size lo adapter dep
    rwa [Nat.sub_add_cancel (by omega : 665 ≤ G)] at h
  all_goals unfold mword decoded; mem_simp

end Blanc.Lift.Init.Member
