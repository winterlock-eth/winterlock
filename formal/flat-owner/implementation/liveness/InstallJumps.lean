import Local.Exact
import Local.Interop

/-! A validated jump into the constructor prefix still targets an instruction
boundary when the runtime and ABI words follow that prefix. No condition on
bytes in the suffix itself is needed. -/
namespace Blanc.Lift.Init
open Jaune
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {p q : ByteArray} {tail : Bytes}

private theorem byte_eq (pre : q.data.toList = p.data.toList ++ tail)
    (k : Nat) (h : k < p.size) (j : k < q.size) : q[k] = p[k] := by
  have lp : k < p.data.toList.length := by simpa only [Array.length_toList,ByteArray.size_data] using h
  have lq : k < q.data.toList.length := by simpa only [Array.length_toList,ByteArray.size_data] using j
  have eq : q.data.toList[k]? = p.data.toList[k]? := by rw [pre,List.getElem?_append_left lp]
  rw [List.getElem?_eq_getElem lq,List.getElem?_eq_getElem lp] at eq
  exact Option.some.inj eq

private theorem noPush_suffix (pre : q.data.toList = p.data.toList ++ tail)
    (k m : Nat) (h : k < p.size) (j : k < q.size) :
    noPushBefore q k m = noPushBefore p k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hp : k < p.size := Nat.lt_of_succ_lt h
      have hq : k < q.size := Nat.lt_of_succ_lt j
      simp only [noPushBefore,hp,hq,↓reduceDIte,byte_eq pre k hp hq,ih _ hp hq]

private theorem valid_suffix (pre : q.data.toList = p.data.toList ++ tail) {k : Nat}
    (valid : jumpdestOk p k = true) : jumpdestOk q k = true := by
  rw [← jumpable_eq_jumpdestOk,jumpable] at valid ⊢
  split at valid
  · rename_i hp
    have hq : k < q.size := by
      have len := congrArg List.length pre
      simp only [Array.length_toList,List.length_append,ByteArray.size_data] at len
      omega
    rw [dite_eq_left hq,byte_eq pre k hp hq,noPush_suffix pre _ _ hp hq]
    exact valid
  contradiction

private theorem node_jumps_suffix (pre : q.data.toList = p.data.toList ++ tail)
    (es : List Entry) (f : SFunc) (a : List AVal)
    (ok : jumpsOkNode p es f a = true) : jumpsOkNode q es f a = true := by
  induction f generalizing a with
  | next n f ih =>
    rw [jumpsOkNode] at ok ⊢
    cases ex : absNinst n a <;> simp only [ex] at ok ⊢
    exact ih _ ok
  | last | ret | undefined => rfl
  | dest _ ih | pcAt _ _ ih => exact ih _ ok
  | branch f g ih jh =>
    rw [jumpsOkNode.eq_def] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok ⊢
    exact ⟨ok.1.imp_right (ih _),ok.2.imp_right fun h => ⟨valid_suffix pre h.1,jh _ h.2⟩⟩
  | branchTo f k ih =>
    rw [jumpsOkNode.eq_def] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok ⊢
    exact ⟨valid_suffix pre ok.1,ok.2.imp_right (ih _)⟩
  | jump k =>
    rw [jumpsOkNode.eq_def] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    exact valid_suffix pre ok
  | callNext k f ih =>
    rw [jumpsOkNode.eq_def] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rw [Bool.and_eq_true] at ok ⊢
    refine ⟨valid_suffix pre ok.1,?_⟩
    have cont := ok.2
    split at cont
    · split at cont <;> try contradiction
      rw [Bool.and_eq_true] at cont ⊢
      exact ⟨valid_suffix pre cont.1,ih _ cont.2⟩
    exact cont

theorem Cert.jumpsOk_suffix (pre : q.data.toList = p.data.toList ++ tail) {c : Cert}
    (ok : Cert.jumpsOk p c = true) : Cert.jumpsOk q c = true := by
  rw [Cert.jumpsOk,List.all_eq_true] at ok ⊢
  exact fun pair mem => node_jumps_suffix pre _ _ _ (ok pair mem)

end Blanc.Lift.Init
