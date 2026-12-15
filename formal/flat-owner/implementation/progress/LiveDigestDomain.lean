import FlatV.LiveDigestRow
import FlatV.LiveDigestSeal

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start budget f δ z op : Nat}
  {body tag : B256} {S : List B256}

theorem domainThen {reserve : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+δ) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+992 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (stack : S.length ≤ 32) (gas : 4900+reserve ≤ G)
    (tail : ∀ (c : Devm) (m : Mem) (dom : B256) g, c.state = b.state → m.size = f+160+δ →
      Mem.Wf m → mword m 64 = Nat.toB256 (f+160) → reserve ≤ g → G ≤ g+4900 →
      Reaches prog s (St c (dom :: Nat.toB256 0 :: body :: Nat.toB256 z ::
        Nat.toB256 op :: tag :: S) m g) t_1873_c139 P) :
    Reaches prog s (St b (body :: Nat.toB256 z :: Nat.toB256 op :: tag :: S)
      M G) t_180c_c96 P := by
  have push := fork.rules_push0
  fpay 9
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size al (by omega) fp (by wroom)
  fwalk 4
  rowMove size -> sz1 atIndex (f+32) withSize (f+64+δ) padding δ
  fpay 30
  fby rx_chainid (rules_chainid fork) (by wroom)
  fwalk 6
  rowMove sz1 -> sz2 atIndex (f+64) withSize (f+96+δ) padding δ
  fpay 20
  fwalk 4
  rowMove sz2 -> sz3 atIndex (f+96) withSize (f+128+δ) padding δ
  fpay 20
  fwalk 6
  rowMove sz3 -> sz4 atIndex (f+128) withSize (f+160+δ) padding δ
  fpay 16
  fwalk 4
  have offset : Bytes.toB256 [160] + Nat.toB256 f = Nat.toB256 (f+32+128) := by
    change Nat.toB256 160 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]
  rw [offset]
  refine hash_buffer (F:=.next (.reg (.swap 0)) (.next (.reg .pop) (.next (.reg (.swap 0)) (.jump 139)))) (f:=f) (n:=128) (δ:=δ) sz4
    (by mem_disch) low (by omega) (by omega) (by unfold mword; mem_simp; exact fp) (by wroom)
    (by change 105 ≤ _; omega) ?_
  intro m word g sz wm fm cost
  change _ ≤ g+105 at cost
  fpay 20
  fwalk 3
  fby rx_jump (fs := prog) (j := 139) (g := t_1873_c139) rfl
  exact tail _ _ _ _ (row_state ..) (by omega) wm fm (by omega) (by omega)

theorem digestDomain (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+δ) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+992 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (valid : op < 7) (mgr : FreshRow s before z) (same : b.state = before.state)
    (stack : S.length ≤ 32) (gas : 37000 ≤ G) (spent : start+37000 ≤ G+budget) :
    Reaches prog s (St b (body :: Nat.toB256 z :: Nat.toB256 op :: tag :: S)
      M G) t_180c_c96 (DigestOut before S start budget (f+992) δ) := by
  refine domainThen (reserve:=32100) fork size wf fp low hi al small stack (by omega) ?_
  intro c m dom g state sz wm fm left paid
  exact digestRow (f:=f+160) (δ:=δ) fork (by omega) wm fm (by omega) (by omega) (by omega) small
    valid mgr (state.trans same) stack (by omega) (by omega)

/-- The body, domain and final statement use the same scratch layout at
any offset. The memory size also includes the trailing partial word. -/
theorem digestBody {n : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+32+n+δ) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+32+n+992 ≤ 65536) (al : M.size%32=0) (small : δ<32)
    (count : ceilDiv n 32 ≤ 100) (valid : op < 7) (mgr : FreshRow s before z)
    (same : b.state = before.state)
    (stack : S.length ≤ 32) (gas : 38000 ≤ G) (spent : start+38000 ≤ G+budget) :
    Reaches prog s (St b (Nat.toB256 (f+32+n) :: Nat.toB256 z :: Nat.toB256 op :: tag :: S)
      M G) t_083a_c126 (DigestOut before S start budget (f+32+n+992) δ) := by
  fpay 1
  fwalk 1
  refine hash_buffer (F:=.next (.push [0x18,0x0c] (by decide)) (.jump 96)) size wf low (by omega) al fp (by wroom) (by omega) ?_
  intro m word g sz wm fm cost
  fpay 11
  fwalk 1
  fby rx_jump (fs := prog) (j := 96) (g := t_180c_c96) rfl
  exact digestDomain (f:=f+32+n) (δ:=δ) fork (by omega) wm fm (by omega) hi (by omega) small valid
    mgr same stack (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live
