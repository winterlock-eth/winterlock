import FlatV.HookComplete
import FlatV.PreviewLoop

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {cfg : Input} {b d : Devm}

private theorem splitHistory (fits : cfg.base + cfg.size ≤ s.data.length)
    (pos : 0 < cfg.size) (full : cfg.size % 128 = 0) (bound : cfg.size ≤ 32768) :
    ∃ ls, Guard.decode 256 (s.data.sliceD cfg.base (cfg.size) 0) = some ls ∧
      ls.length*128 = cfg.size ∧
      s.data.drop cfg.base = Guard.encode ls ++ (s.data.drop cfg.base).drop (cfg.size) := by
  let bs := s.data.sliceD cfg.base (cfg.size) 0
  have n : bs.length = cfg.size := sliceD_length ..
  have decoded : ∃ ls, Guard.decode 256 bs = some ls := by
    unfold Guard.decode
    rw [ite_eq_left (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨ls,h⟩ := decoded
  have enc := (Guard.decode_iff.mp h).1
  refine ⟨ls,h,by rw [← Guard.encode_length,← enc,n],?_⟩
  rw [← enc]
  unfold bs
  rw [List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega),List.take_append_drop]

theorem internal : Internal 256 := by
  intro s b d cfg M f n G tag S fork small base fits room ok run
  rw [workspace,Nat.add_assoc] at room
  obtain ⟨nz,enabled,_,m,_,same,left,q⟩ := transaction fork room ok run
  obtain ⟨pos,full,bound,_,p⟩ := bounds (cfg:=cfg) ok small q
  obtain ⟨ls,decoded,len,bytes⟩ := splitHistory (cfg:=cfg) fits pos full bound
  have space : Room m (f+128) (ls.length*448+n) := ⟨left.wf,left.free,left.low,by
    have := left.high
    omega⟩
  obtain ⟨scan,perm,rest⟩ := loop (cfg:=cfg) (i:=0) (prior:=0) base fork ok ls space bytes
    (by omega) bound p
  refine ⟨?_,perm.trans same,rest⟩
  rw [sameState s same] at scan
  unfold Guard.preview
  rw [ite_eq_right nz,ite_eq_left enabled,ite_eq_right (by decide : (256:Nat) ≠ 0),decoded]
  exact scan

/-- Every successful history preview on the concrete 256-link fixture
satisfies the oldest-first evidence model in the initial mapping. -/
theorem preview_history (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    Guard.preview (permissions s b) 256 (atWord s 4) (atWord s 36)
      (s.data.sliceD 132 (cdw s 100) 0) = some true :=
  preview_abi internal fork image fresh sel offset run yes

theorem hook_history : Hook.Sound 256 := Hook.compiled rfl internal

end Blanc.Lift.FlatTransactionGuard
