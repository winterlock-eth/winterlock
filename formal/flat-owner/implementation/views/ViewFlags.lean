import FlatV.ViewRead

/-! The six permission constants. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}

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

/-- Each constant's wrapper pushes its value and jumps to entry 1. -/
def entry (v : UInt8) : SFunc :=
  .dest (.next (.push [0x02, 0x74] (by decide)) (.next (.push [v] (by simp))
    (.next (.reg (.dup 1)) (.jump 1))))

/-- The free memory of a fresh call, with a cap `L` of 256 bytes. -/
theorem startFacts {L : Nat} (hL256 : L = 256) :
    Mem.Wf startMem ∧ mword startMem 64 = Nat.toB256 128 ∧ startMem.size % 32 = 0 ∧ L ≤ 2^32 ∧
      L % 32 = 0 ∧ startMem.size ≤ L ∧ calculateMemoryGasCost L = 24 ∧
      calculateMemoryGasCost startMem.size = 9 ∧ startMem.size = 96 := by
  subst hL256
  refine ⟨startRoom.wf, startRoom.free, by rw [startSize], by decide, by decide, by rw [startSize]; decide,
    by decide, by rw [startSize]; decide, startSize⟩

/-- Entry 1: store the low byte at the free pointer and return it (entry 116). -/
theorem finishWord {v : Nat} {t : B256} (fork : CoveredFork s.benvStat.fork) (small : v < 256)
    (room : S.length ≤ 4) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 v :: t :: S) startMem G) t_0274_c1 (Returns (toU8 (be 32 v))) := by
  have push := fork.rules_push0
  obtain ⟨L, hL256⟩ : ∃ L, L = 256 := ⟨_, rfl⟩
  obtain ⟨wf, fp, al, hLb, hL, hM, k256, k96, sz⟩ := startFacts hL256
  have hcm := calc_mono hM
  unfold t_0274_c1
  fpay 30
  fwalk 2
  rdfp
  fwalk 5
  wr (128)
  fpay 20
  fwalk 3
  refine Reaches.jump (g := t_01bb_c116) rfl (returnFrom (f := 128) (e := 160) rfl (by wv) fp al
    (by decide) (by decide) (by omega) (by omega) (by slen) (by omega) ?_)
  rw [show 160 - 128 = 32 by rfl, read_word, vk, lit_eq _ (by decide), and_eq, toBytes_toB256]
  have h255 : Bytes.toNat [255] = 255 := by decide
  rw [h255, Nat.mod_eq_of_lt (show v < 2^256 by omega), show (255 : Nat) % 2^256 = 255 by norm_num, and_8,
    Nat.mod_eq_of_lt (show v < 2^8 by omega)]

private theorem halts (v : UInt8) (sel : Nat) (fork : CoveredFork s.benvStat.fork) (gas : 300 ≤ G) :
    Reaches prog s (St b [Nat.toB256 sel] startMem G) (entry v) (Returns (toU8 (be 32 v.toNat))) := by
  have push := fork.rules_push0
  unfold entry
  fpay 30
  fwalk 4
  refine Reaches.jump (g := t_0274_c1) rfl ?_
  have e : Bytes.toB256 [v] = Nat.toB256 v.toNat := by
    rw [lit_eq _ (by simp)]
    congr 1
    simp [Bytes.toNat, Bytes.toNat.aux]
  rw [e]
  exact finishWord fork v.toNat_lt (by simp) (by omega)

private theorem target (right : Right) :
    ∃ k c, route (Nat.toB256 right.selector) k 10 tree c = true ∧
      prog[k]? = some (entry right.bit.toUInt8) ∧ c ≤ 134 := by
  cases right
  · exact ⟨225,134,by decide +kernel,rfl,by decide⟩
  · exact ⟨230,112,by decide +kernel,rfl,by decide⟩
  · exact ⟨227,111,by decide +kernel,rfl,by decide⟩
  · exact ⟨221,111,by decide +kernel,rfl,by decide⟩
  · exact ⟨218,111,by decide +kernel,rfl,by decide⟩
  · exact ⟨224,112,by decide +kernel,rfl,by decide⟩

/-- Each permission constant returns its single-bit mask as a full ABI word. -/
theorem flag (right : Right) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = right.selector) (gas : 510 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 right.bit) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨k,c,checked,lookup,bound⟩ := target right
  have h := halts (s := s) (b := b) (G := b.gasLeft-(c+74)) right.bit.toUInt8 right.selector fork (by omega)
  rw [show right.bit.toUInt8.toNat = right.bit by cases right <;> rfl] at h
  exact readView image fresh fork value lo hi sel checked lookup (by cases right <;> decide) (by omega) h

end Blanc.Lift.FlatSafeOwner.Views
