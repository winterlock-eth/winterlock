import FlatV.DigestHash
import FlatV.RowLookup

/-! Compose the body, domain, fresh row stamp and final statement. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def retirementHash (s : Sevm) (plan stamp epoch : Nat) :=
  let version := 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac
  let dom := Hk (be 32 version ++ be 32 (chainOf s) ++ be 32 (ownerOf s) ++ be 32 plan)
  let body := Hk (be 32 (cdw s 36) ++ be 32 epoch)
  Hk (be 32 dom ++ be 32 3 ++ be 32 (cdw s 4) ++ be 32 stamp ++ be 32 body)

def oldEpoch (w : Nat → Nat) (group : Nat) :=
  w (headSlot (w 0 % 2^64) group + 1) % 2^64

theorem digestStart {f z group n : Nat} (room : Room M f (96+n)) (_hg : group < 2^64) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 group :: Nat.toB256 z :: tag :: S) M G) t_0a5c_c73 (.returned d)) :
    let body := mapSlot group (oldEpoch (sto b s.currentTarget) group)
    ∃ a u m gas t tail digest, a.getStor = b.getStor ∧ Room m (f+96) n ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 body :: Nat.toB256 z :: Nat.toB256 3 :: t :: tail) m gas)
        t_180c_c96 (.done (.returned u)) ∧ u.stack = digest :: tail ∧ d.stack = digest :: S ∧ d.memory = u.memory := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  obtain ⟨u,Y,_,_,len,⟨_,first⟩,st,p⟩ := capture (k := 126) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨digest,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨_,last⟩ := ric_ret p
  cases last
  onorm at first
  simp only [scratch,mask64,List.set,Nat.add_comm 1] at first
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at first
  onorm at first
  have go := hashBody (f := f) (n := n) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) first
  obtain ⟨m,gas,room,keep,runDom⟩ := go
  simp (disch := mem_disch) only [read_64,read_write_disj,read_write_word,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8] at runDom
  refine ⟨_,u,m,gas,_,_,digest,?_,room,?_,runDom,st,rfl,rfl⟩
  · funext a
    simp only [afterSload_getStor]
  intro i low high
  rw [keep i low high]
  unfold mword
  mem_simp

theorem digestFinish {f role z body dom n : Nat}
    (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128)
    (room : Room M f (320+(320+(320+(192+n)))))
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 dom :: Nat.toB256 0 :: Nat.toB256 body ::
      Nat.toB256 z :: Nat.toB256 role :: tag :: S) M G) t_1873_c139 (.done (.returned d))) :
    d.stack = Nat.toB256 (statementWord dom role z (lookupData (sto b s.currentTarget) z).stamp body) :: S ∧ (∃ g, Room d.memory g n ∧ f ≤ g) ∧ Keeps M d.memory f := by
  have p := run
  ow at p
  obtain ⟨_,u,f1,p⟩ := enter (k := 75) (by decide) rfl p
  obtain ⟨_,ptr,hs,frame,le,keep⟩ := rowLookup fork room hz f1
  rw [St.self hs rfl] at p
  ow at p
  obtain ⟨_,_,enc,p⟩ := enter (k := 150) (by decide) rfl p
  have high := frame.room.high
  have stamp := frame.stamp
  unfold mword at stamp
  have fp := frame.room.free
  have wf := frame.room.wf
  onorm at enc
  simp only [List.set,Nat.add_comm 32 ptr,read_snd,read_extend,stamp,fp] at enc
  onorm at enc
  obtain ⟨m,_,ready,packed,word,rfl⟩ := packStatement (f := ptr+320) (n := n) (by
    refine ⟨by mem_disch,?_,frame.room.low,high⟩
    simp only [read_extend,fp]) hz enc
  obtain ⟨ans,left,last⟩ := hashStatement ready p
  rw [word] at ans
  refine ⟨ans,⟨_,left,by omega⟩,?_⟩
  intro i low hi
  have h := Nat.le_trans hi (Nat.le_trans le (Nat.le_add_right ptr 320))
  rw [last i low h,packed i low h,← keep i low hi]
  rfl

/-- Space for the body, domain, row lookup (including the stale path) and final statement. -/
def digestSpace := 96 + 160 + 3 * 320 + 192

theorem digest_bytes {f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (digestSpace+n)) (signer : cdw s 4 < 2^128) (group : cdw s 36 < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0a5c_c73 (.returned d)) :
    let w := sto b s.currentTarget
    d.stack = Nat.toB256 (retirementHash s (w 1) (lookupData w (cdw s 4)).stamp
      (oldEpoch w (cdw s 36))) :: S ∧ Space d.memory n ∧ Keeps M d.memory f := by
  rw [show digestSpace+n = (96 + (160 + (320+(320+(320+(192+n)))))) by unfold digestSpace; omega] at room
  obtain ⟨a,u,_,_,_,_,v,eq,r,first,p,stack,ret,mem⟩ := digestStart room group fork run
  obtain ⟨_,_,r',second,p'⟩ := hashDomain r fork p
  obtain ⟨final,remaining,last⟩ := digestFinish fork signer r' p'
  have same : sto a s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun eq) s.currentTarget)
  have loaded : sto (afterSload s a (Nat.toB256 1)) s.currentTarget = sto b s.currentTarget :=
    (funext (sto_afterSload s a _ s.currentTarget)).trans same
  rw [loaded,same,stack] at final
  rw [ret,(List.cons.inj final).1,mem]
  refine ⟨rfl,?_,?_⟩
  · exact ⟨_,remaining.choose_spec.1⟩
  intro i low hi
  have h1 := Nat.le_trans hi (Nat.le_add_right f 96)
  have h2 := Nat.le_trans h1 (Nat.le_add_right _ 160)
  exact (last i low h2).trans ((second i low h1).trans (first i low hi))

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.digest_bytes
