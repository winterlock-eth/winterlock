import FlatV.BuildGenesis
import FlatV.BuildTail

/-! # Slot 0 and the genesis, walked forward

`build_store` (0x222): slot 0's read, its new value from the block time, the
write (warm after the read, so at most 20,000 gas), the root key struct at
0x340, `_genesis` and the rest of the announce function. At most 35,011 gas:
12,911 exact, at most 2,100 for the read and 20,000 for the write. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {d : B256} {S : List B256}

theorem build_store (fork : CoveredFork s.benvStat.fork) (code : Constant s) (static : s.isStatic = false)
    (len : S.length ≤ 900) (sz : M.size = 832) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 832)
    {pk : Nat} (root : stampWord s pk ≠ 0) {w384 : B256} :
    Reaches prog s (St b (Nat.toB256 Flat.Storage.lsfId :: Nat.toB256 pk :: w384 :: d :: S) M (G + 35011))
      t_0222_c3 (Done G S) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 3
  refine Reaches.sload fork (by omega) (by blen) fun G1 l1 u1 => ?_
  refine Reaches.pay 32905 (by omega) fun g e => ?_
  rwalk 10
  fby rx_timestamp (by wroom)
  rwalk 9
  refine Reaches.sstoreWarm fork static (by omega) fun G2 l2 u2 => ?_
  refine Reaches.pay 12844 (by omega) fun g2 e2 => ?_
  rwalk 2
  frs 64 832 (Nat.toB256 832) (by mvalh fp)
  rwalk 4
  fws 64 832 832 3
  rwalk 2
  fws 832 832 864 6
  rwalk 5
  fws 864 864 896 6
  rwalk 5
  fws 896 896 928 6
  rwalk 5
  fws 928 928 960 6
  rwalk 6
  refine Reaches.callRunS (by stk) rfl (build_register (pk := pk) fork code (by blen) sz (by mem_disch)
    (by unfold mword; mval) root) fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨-,m1,g1,rfl,⟨wf1,fp1,-,-⟩,k1⟩ := genesis (f := 960) (n := 0) fork code
    ⟨by mem_disch,by mval,by omega,by omega⟩ run
  change g1 = _ at gas
  subst gas
  change m1.size = 3104 at sz
  have h896 : mword m1 896 = Nat.toB256 Flat.Storage.lsfId := by
    rw [k1 896 (by omega) (by omega)]; unfold mword; mval
  have h928 : mword m1 928 = Nat.toB256 pk := by
    rw [k1 928 (by omega) (by omega)]; unfold mword; mval
  exact (build_configured fork static (by blen) sz wf1 fp1 h896 h928 rfl).mono
    fun _ h => Done.mono (by omega) h

end Blanc.Lift.Init.Member
