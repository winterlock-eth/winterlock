import FlatV.RetireWrite
import FlatV.LiveMemory
import FlatV.LiveCode

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G p : Nat} {S : List B256}

/-- The final manager call checks the updated storage. The scratch words may
have changed, but neither the allocator nor the code seen by EXTCODEHASH did. -/
def CheckAfter (s : Sevm) (b : Devm) (M : Mem) (f n a slot : Nat) : Prop :=
  ∀ (c : Devm) (N : Mem) (g : Nat) (tag : B256) (T : List B256), Effect s b c slot →
    (∀ i, c.getCode i = b.getCode i) → (∀ i, extHash c i = extHash b i) →
    N.size = M.size → Room N f (1152+n) → T.length ≤ 20 → 75000 ≤ g →
    ∃ (u : Devm) (m : Mem) (h : Nat), g ≤ h+75000 ∧ f+832 ≤ m.size ∧ m.size%32=0 ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+832) ∧ SFunc.RunExact prog s
        (St c (Nat.toB256 a :: tag :: T) N g) t_13a3_c90 (.returned (St u T m h))

def CommitDone (S : List B256) (gas budget : Nat) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (g : Nat), gas ≤ g+budget ∧ o = .returned (St u S m g)

private theorem length32 (p : Nat) :
    (Bytes.toB256 [32] + Nat.toB256 p - Nat.toB256 p).toNat = 32 := by
  change (Nat.toB256 32 + Nat.toB256 p - Nat.toB256 p).toNat = 32
  rw [add_eq,sub_eq,toNat_toB256']
  omega

private theorem covers (aligned : M.size % 32 = 0) (p : Nat) (v : B256) :
    p + 32 ≤ (M.write p v.toBytes).size := by
  rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
  exact (OwnerEvm.memExtSize_ge _ _ _).resolve_right (by decide)

theorem commitEvent {k a l ptr group z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 p)
    (low : 128 ≤ p) (inside : p ≤ M.size) (high : p+32 ≤ 65536)
    (al : M.size % 32 = 0) (stack : S.length ≤ 10) (gas : 5000 ≤ G) :
    Reaches prog s (St b (k :: a :: l :: ptr :: group :: z :: t :: S) M G)
      t_129a_c59 (CommitDone S G 5000) := by
  have hp : (Nat.toB256 p).toNat = p := by
    rw [toNat_toB256',Nat.mod_eq_of_lt (by omega)]
  fpay 10
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 21
  fwalk 1
  fby rx_mloadN (i' := 64) rfl rfl al (by omega) fp (by wroom)
  fwalk 5
  refine Reaches.write hp al (by omega) (by omega) (by omega) fun _ _ => ?_
  fpay 1500
  fwalk 9
  fby rx_mloadN (i' := 64) (v := Nat.toB256 p) rfl rfl (write_aligned al _ _)
    (le_trans (by omega) (write_ge al _ _)) (by rw [read_write_disj wf (.inl (by omega))]; exact fp)
    (by wroom)
  fwalk 4
  fby rx_log2In (c := 1381) write hp (length32 p) rfl (write_aligned al _ _)
    (covers al _ _) rfl
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,by omega,rfl⟩

end Blanc.Lift.FlatSafeOwner.Live
