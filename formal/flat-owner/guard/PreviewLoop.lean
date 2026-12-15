import FlatV.PreviewPermit

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {cfg : Input} {b d : Devm} {M : Mem} {G f n i : Nat} {tag : B256} {S : List B256}
    {l : Guard.Link} {prior : Guard.Word} {rest : Bytes}

private theorem advance (room : Room M (f+96) (192+n)) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G) t_04e6_c5 (.done (.returned d))) :
    Guard.bind prior l ≠ 0 ∧ ∃ m g, Room m (f+288) n ∧
    SFunc.RunCut prog s [] (St b (Nat.toB256 (i+96) :: Nat.toB256 (Guard.bind prior l).val ::
      Nat.toB256 0 :: (inputs cfg ++ tag :: S)) m g) t_0461_c4 (.done (.returned d)) := by
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=33) (by decide) rfl p
  obtain ⟨nz,_,_,rfl,left,_⟩ := stamp room le_rfl words.ctx words.auth words.acc a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl⟩ := checkedAdd (x:=i) (y:=96) a
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  exact ⟨fun h => nz (congrArg Fin.val h),_,_,left,p⟩

theorem loop (base : cfg.base < 2^68) (fork : CoveredFork s.benvStat.fork) (ok : Good d) (ls : List Guard.Link)
    (room : Room M f (ls.length*288+n))
    (bytes : s.data.drop (cfg.base+i) = Guard.encode ls ++ rest)
    (len : i+ls.length*96 = cfg.size) (bound : cfg.size ≤ 24576)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: Nat.toB256 prior.val :: Nat.toB256 0 ::
      (inputs cfg ++ tag :: S)) M G) t_0461_c4 (.done (.returned d))) :
    Guard.scan (permissions s b) (cfg.stamp) prior ls = some true ∧
    d.state = b.state ∧ ∃ j, Room d.memory j n := by
  induction ls generalizing b M f i prior G with
  | nil =>
    simp only [inputs,List.cons_append,List.nil_append] at p
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at len
    ow at p
    obr p with done
    · onorm at done
      omega
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    have same := ok.ne rfl
    have eq := congrArg B256.toNat (eqCheck_ne_zero same)
    rw [B256.toNat_toB256_of_lt cfg.stamp.isLt,B256.toNat_toB256_of_lt prior.isLt] at eq
    refine ⟨?_,rfl,f,by change Room M f n; simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add] using room⟩
    rw [Guard.scan,decide_eq_true (show prior = cfg.stamp by exact Fin.ext eq.symm)]
  | cons l ls ih =>
    simp only [List.length_cons] at room len
    have low := room.low
    rw [show (ls.length+1)*288+n = 96+(192+(ls.length*288+n)) by omega] at room
    simp only [inputs,List.cons_append,List.nil_append] at p
    ow at p
    obr p with done
    swap
    · onorm at done
      omega
    obtain ⟨tail,_,_,left,words,p⟩ := readLink (cfg:=cfg) (prior:=prior) base room (by omega) bytes p
    obtain ⟨yes,b',_,_,perm,left,words,p⟩ := permit (cfg:=cfg) (prior:=prior) fork ok low left words p
    obtain ⟨nz,_,_,left,p⟩ := advance (cfg:=cfg) (prior:=prior) left words p
    obtain ⟨scan,keep,rest⟩ := ih left tail (by omega) p
    refine ⟨?_,keep.trans perm,rest⟩
    rw [Guard.scan,ite_eq_left yes,ite_eq_right nz,← sameState s perm]
    exact scan

end Blanc.Lift.FlatTransactionGuard
