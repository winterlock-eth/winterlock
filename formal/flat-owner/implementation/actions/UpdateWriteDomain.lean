import FlatV.LiveRowWrite
import FlatV.UpdateFactFinish
import FlatV.LiveDigestDomain

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp G pad n : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem domain (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+n))
    (size : M.size = f+pad) (al : M.size%32=0) (small : pad < 32)
    (high : f ≤ 80000) (stack : S.length ≤ 36) (gas : 6000 ≤ G)
    (tail : ∀ (m : Mem) g, m.size=f+160+pad → Room m (f+160) n → Keeps M m f → G ≤ g+6000 →
      Reaches prog s (St (afterSload s b (Nat.toB256 1))
        (Nat.toB256 (domainWord s (words s b 1)) :: Nat.toB256 0 :: Nat.toB256 hp :: S)
        m g) t_1fc7_c143 P) :
    Reaches prog s (St b (Nat.toB256 hp :: Nat.toB256 0 :: S) M G) t_1f5e_c100 P := by
  have push := fork.rules_push0
  have low := room.low
  have wide := room.high
  have wf := room.wf
  fpay 20
  fwalk 6
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 4
  rowMove size -> a atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 30
  fby rx_chainid (rules_chainid fork) (by wroom)
  fwalk 6
  rowMove a -> c atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 20
  fwalk 4
  rowMove c -> d atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 20
  fwalk 6
  rowMove d -> e atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 16
  fwalk 4
  have offset : Bytes.toB256 [160] + Nat.toB256 f = Nat.toB256 (f+32+128) := by
    change Nat.toB256 160 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]
  rw [offset]
  refine hash_value (F:=.next (.reg (.swap 0)) (.next (.reg .pop) (.next (.reg (.swap 0)) (.jump 143))))
    (f:=f) (n:=128) (δ:=pad) e (by mem_disch) low (by omega) (by omega)
    (by unfold mword; mem_simp; exact room.free) (by wroom) (by change 105 ≤ _; omega) ?_
  intro m word g sz wm fm cost eq keep
  change _ ≤ g+105 at cost
  fpay 20
  fwalk 3
  fby rx_jump (fs := prog) (j := 143) (g := t_1fc7_c143) rfl
  onorm at eq
  simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,
    Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at eq
  rw [eq]
  refine tail m _ (sz.trans e) ⟨wm,fm,by omega,by omega⟩ (Keeps.thenKeep ?_ keep le_rfl) (by omega)
  intro j l h
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Update
