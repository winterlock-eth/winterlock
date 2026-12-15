import FlatV.LiveDispatch
import FlatV.Select
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {G : Nat}

inductive Right where
  | manage | rotate | issue | transaction | message | recover

def Right.selector : Right → Nat
  | .manage => 0x5bf341c1
  | .rotate => 0x250cc8d6
  | .issue => 0x32235cdf
  | .transaction => 0x68fa8822
  | .message => 0x721672d8
  | .recover => 0x5a7c04d6

def Right.bit : Right → Nat
  | .manage => 1
  | .rotate => 2
  | .issue => 4
  | .transaction => 8
  | .message => 16
  | .recover => 32

private def entry (v : UInt8) : SFunc :=
  .dest (.next (.push [2,109] (by decide)) (.next (.push [v] (by simp))
    (.next (.reg (.dup 1)) (.jump 2))))

theorem finishWord {w : B256} {S : List B256} (gas : 20 ≤ G) (room : S.length ≤ 4) :
    Halts prog s (St b (Nat.toB256 160 :: S) (startMem.write 128 w.toBytes) G) t_01db_c88 := by
  hpay 20
  hwalk 2
  have sz : startMem.size = 96 := by unfold startMem; rw [Mem.size_write_word_at]; rfl
  have fp : Bytes.toB256 (startMem.read 64 32).1 = Nat.toB256 128 := by
    unfold startMem
    rw [read_write_word Mem.wf_empty,toB256_toU8_be]
  have size (w : B256) : (startMem.write 128 w.toBytes).size = 160 := by rw [Mem.size_write_word_at,sz]; decide
  have free (w : B256) : Bytes.toB256 ((startMem.write 128 w.toBytes).read 64 32).1 = Nat.toB256 128 := by
    rw [read_write_disj (by unfold startMem; mem_disch) (Or.inl (by decide))]
    exact fp
  hby rx_mloadN (i' := 64) (v := Nat.toB256 128) rfl (size _) (by decide) (by decide) (free _) (by wroom)
  hwalk 4
  exact Halts.returnIn (i' := 128) (sz' := 32) rfl rfl (size _) (by decide) (by decide)

private theorem halts (v : UInt8) (sel : Nat) (gas : 96 ≤ G) :
    Halts prog s (St b [Nat.toB256 sel] startMem G) (entry v) := by
  have sz : startMem.size = 96 := by unfold startMem; rw [Mem.size_write_word_at]; rfl
  have fp : Bytes.toB256 (startMem.read 64 32).1 = Nat.toB256 128 := by
    unfold startMem
    rw [read_write_word Mem.wf_empty,toB256_toU8_be]
  hpay 96
  unfold entry
  hwalk 4
  hby rx_jump (fs := prog) (j := 2) (g := t_026d_c2) rfl
  hwalk 2
  hby rx_mloadN (M := startMem) (i' := 64) (v := Nat.toB256 128) rfl sz (by decide) (by decide) fp (by wroom)
  hwalk 5
  hby rx_mstoreN (M := startMem) (i' := 128) (c := 9) rfl sz (by decide) rfl
  hwalk 3
  hby rx_jump (fs := prog) (j := 88) (g := t_01db_c88) rfl
  exact finishWord (by omega) (by simp)

private theorem answer (v : UInt8) (sel : Nat) {d : Devm}
    (run : SFunc.Run prog s (St b [Nat.toB256 sel] startMem G) (entry v) (.halted d)) :
    d.output = toU8 (be 32 v.toNat) := by
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  unfold startMem at out
  mem_simp at out
  onorm at out
  mem_simp at out
  onorm at out
  mem_simp at out
  have h : v.toNat < 256 := v.toNat_lt
  simpa (disch := omega) only [Nat.mod_eq_of_lt] using out

private theorem target (right : Right) :
    ∃ k c, route (Nat.toB256 right.selector) k 10 tree c = true ∧
      prog[k]? = some (entry right.bit.toUInt8) ∧ c ≤ 135 := by
  cases right
  · exact ⟨174,133,by decide +kernel,rfl,by decide⟩
  · exact ⟨175,90,by decide +kernel,rfl,by decide⟩
  · exact ⟨177,134,by decide +kernel,rfl,by decide⟩
  · exact ⟨170,112,by decide +kernel,rfl,by decide⟩
  · exact ⟨167,111,by decide +kernel,rfl,by decide⟩
  · exact ⟨173,111,by decide +kernel,rfl,by decide⟩

/-- Each permission constant returns its single-bit mask as a full ABI word. -/
theorem flag (right : Right) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = right.selector) (gas : 305 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 right.bit) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨k,c,checked,lookup,bound⟩ := target right
  obtain ⟨d,r⟩ := halts (s := s) (b := b) (G := b.gasLeft-(c+74))
    right.bit.toUInt8 right.selector (by omega)
  have full := dispatched fork value lo hi sel checked lookup r
  rw [Nat.add_assoc,Nat.sub_add_cancel (by omega),← St.self fresh.1 fresh.2] at full
  obtain ⟨ex⟩ := lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩
  have eq := answer _ _ (_root_.Blanc.Lift.Init.Member.erase_exact r)
  rw [show right.bit.toUInt8.toNat = right.bit by cases right <;> rfl] at eq
  exact ⟨d,⟨ex⟩,eq,Routes.view_storage image fresh fork ex (by rw [sel]; cases right <;> decide),
    fun _ e => Exec.result_unique e ex⟩

end Blanc.Lift.FlatSafeOwner.Views
