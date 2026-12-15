import FlatV.ViewRead
import FlatV.GrantDomain

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b before : Devm} {M : Mem} {f G z op : Nat}
  {tag : B256} {S : List B256}

/-- All five public digest routes return the computed word at the current
free pointer, including after a blank-row allocation. -/
theorem returnDigest {v : Nat} (wf : Mem.Wf M) (size : M.size = f)
    (fp : mword M 64 = Nat.toB256 f) (lo : 128 ≤ f) (hi : f ≤ 8192) (al : f%32=0)
    (len : S.length ≤ 4) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 v :: S) M G) t_01ed_c169 (Returns (toU8 (be 32 v))) := by
  have aligned : M.size%32=0 := by omega
  have free (w : B256) : mword (M.write f w.toBytes) 64 = Nat.toB256 f := by
    unfold mword
    rw [read_write_disj wf (Or.inl (by omega))]
    exact fp
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) rfl rfl aligned (by omega) fp (by wroom)
  fwalk 2
  rowMove size -> afterSize atIndex f withSize (f+32) padding 0
  fpay 50
  fwalk 3
  fby rx_jump (fs := prog) (j := 57) (g := t_01db_c57) rfl
  fwalk 2
  fby rx_mloadN (i' := 64) rfl afterSize (by omega) (by omega) (free _) (by wroom)
  fwalk 4
  refine returnBytes (p := f) (n := 32) (by onorm) (by onorm; omega) afterSize (by omega) le_rfl ?_
  mem_simp

theorem digestBody {n : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+32+n) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+32+n+992 ≤ 4096) (al : M.size%32=0)
    (count : ceilDiv n 32 ≤ 100) (valid : op < 7) (width : z < 2^128)
    (same : b.state = before.state) (stack : S.length ≤ 32) (gas : 48000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (f+32+n) :: Nat.toB256 z :: Nat.toB256 op :: tag :: S)
      M G) t_083a_c126 (GrantOut before S G 38000 (f+32+n+992) 0 10000) := by
  fpay 1
  fwalk 1
  refine hash_buffer (F:=.next (.push [0x18,0x0c] (by decide)) (.jump 96)) (δ:=0) size wf low
    (by omega) al fp (by wroom) (by omega) ?_
  intro m word g sz wm fm cost
  fpay 11
  fwalk 1
  fby rx_jump (fs := prog) (j := 96) (g := t_180c_c96) rfl
  exact grantDomain (f:=f+32+n) (δ:=0) fork (by omega) wm fm (by omega) (by omega) (by omega) (by decide)
    valid (.view width hi) same stack (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
