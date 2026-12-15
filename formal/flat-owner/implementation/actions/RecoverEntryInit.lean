import FlatV.LiveDigestDomain

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ : Nat} {S : List B256}
    {k : SFunc} {P : Outcome → Prop}

/-- Shared empty group-head allocation before reading the current head. -/
def initHead (k : SFunc) : SFunc :=
  .next (.push [0x40] (by decide)) (.next (.reg (.dup 0)) (.next (.reg .mload)
  (.next (.push [0x60] (by decide)) (.next (.reg (.dup 0)) (.next (.reg (.dup 2))
  (.next (.reg .add) (.next (.reg (.dup 3)) (.next (.reg .mstore)
  (.next (.push [] (by decide)) (.next (.reg (.dup 0)) (.next (.reg (.dup 3))
  (.next (.reg .mstore) (.next (.push [0x20] (by decide)) (.next (.reg (.dup 0))
  (.next (.reg (.dup 4)) (.next (.reg .add) (.next (.reg (.dup 2))
  (.next (.reg (.swap 0)) (.next (.reg .mstore) (.next (.reg (.swap 2))
  (.next (.reg (.dup 4)) (.next (.reg .add) (.next (.reg (.dup 1))
  (.next (.reg (.swap 0)) (.next (.reg .mstore) (.next (.reg (.dup 0)) k))))))))))))))))))))))))))

theorem initHeadRun (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (low : 128 ≤ f)
    (lo : f ≤ M.size+32) (hi : M.size ≤ f+63) (upper : f+96 ≤ 65536)
    (aligned : M.size%32=0) (al : (f+δ)%32=0) (small : δ<32)
    (stack : S.length ≤ 36) (gas : 2000 ≤ G)
    (tail : ∀ (m : Mem) g, G ≤ g+2000 → m.size = f+96+δ → Mem.Wf m →
      mword m 64 = Nat.toB256 (f+96) →
      Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 96 ::
        Nat.toB256 32 :: Nat.toB256 64 :: S) m g) k P) :
    Reaches prog s (St b S M G) (initHead k) P := by
  have push := fork.rules_push0
  fpay 40
  fwalk 2
  fby rx_mloadN (i':=64) rfl rfl aligned (by omega) fp (by wroom)
  fwalk 5
  rw [show Nat.toB256 f + Bytes.toB256 [96] = Nat.toB256 (f+96) from add_eq _ 96]
  fby rx_mstoreN (i':=64) (n:=M.size) (c:=3) rfl rfl
    (by rw [memExtSize_of_le aligned (by omega),Nat.sub_self]) rfl
  fwalk 3
  have sz0 : (M.write 64 (Nat.toB256 (f+96)).toBytes).size = M.size :=
    Mem.size_write_word_of_le rfl (by omega)
  rowMove sz0 -> sz1 atIndex f withSize (f+32+δ) padding δ
  fpay 30
  fwalk 6
  rowMove sz1 -> sz2 atIndex (f+32) withSize (f+64+δ) padding δ
  fpay 30
  fwalk 5
  rowMove sz2 -> sz3 atIndex (f+64) withSize (f+96+δ) padding δ
  fpay 3
  fwalk 1
  refine tail _ _ (by omega) sz3 (by mem_disch) ?_
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live
