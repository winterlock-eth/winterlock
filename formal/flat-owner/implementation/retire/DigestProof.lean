import FlatV.DigestHash
import FlatV.RowLaw

/-! Compose the body, domain, fresh row stamp and final statement. Connect the result to the pre-state model. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def oldEpoch (w : Nat → Nat) (group : Nat) :=
  w (headSlot (w 0 % 2^64) group + 1) % 2^64

theorem digestStart {f z group n : Nat} (room : Room M f (96+n)) (_hg : group < 2^64) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 group :: Nat.toB256 z :: tag :: S) M G) t_0a32_c70 (.returned d)) :
    let body := mapSlot group (oldEpoch (sto b s.currentTarget) group)
    ∃ a u m gas t tail digest, a.getStor = b.getStor ∧ Room m (f+96) n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 body :: Nat.toB256 z :: Nat.toB256 3 :: t :: tail) m gas)
        t_172f_c95 (.done (.returned u)) ∧ u.stack = digest :: tail ∧ d.stack = digest :: S := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  obtain ⟨u,Y,_,_,len,⟨_,first⟩,st,p⟩ := capture (k := 123) fork (by decide) rfl rfl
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
  obtain ⟨m,gas,room,runDom⟩ := go
  simp (disch := mem_disch) only [read_64,read_write_disj,read_write_word,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8] at runDom
  refine ⟨_,u,m,gas,_,_,digest,?_,room,runDom,st,rfl⟩
  funext a
  simp only [afterSload_getStor]

theorem digestFinish {f z body dom : Nat}
    (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128)
    (room : Room M f (320+(320+(320+192))))
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 dom :: Nat.toB256 0 :: Nat.toB256 body ::
      Nat.toB256 z :: Nat.toB256 3 :: tag :: S) M G) t_1796_c139 (.done (.returned d))) :
    d.stack = Nat.toB256 (statementWord dom z (lookupData (sto b s.currentTarget) z).stamp body) :: S := by
  have p := run
  ow at p
  obtain ⟨_,u,f1,p⟩ := enter (k := 74) (by decide) rfl p
  obtain ⟨_,ptr,hs,frame⟩ := rowLookup fork room hz f1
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
  obtain ⟨m,_,ready,word,rfl⟩ := packStatement (f := ptr+320) (by
    refine ⟨by mem_disch,?_,frame.room.low,high⟩
    simp only [read_extend,fp]) hz enc
  have ans := hashStatement ready p
  rw [word] at ans
  exact ans

/-- Space for the body, domain, row lookup (including the stale path) and final statement. -/
def digestSpace := 96 + (160 + (320+(320+(320+192))))

theorem digest_bytes {f : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f digestSpace) (signer : cdw s 4 < 2^128) (group : cdw s 36 < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0a32_c70 (.returned d)) :
    let w := sto b s.currentTarget
    d.stack = Nat.toB256 (retirementHash s (w 1) (lookupData w (cdw s 4)).stamp
      (oldEpoch w (cdw s 36))) :: S := by
  unfold digestSpace at room
  obtain ⟨a,u,_,_,_,_,v,eq,r,p,stack,ret⟩ := digestStart room group fork run
  obtain ⟨_,_,r',p'⟩ := hashDomain r fork p
  have final := digestFinish fork signer r' p'
  have same : sto a s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun eq) s.currentTarget)
  have loaded : sto (afterSload s a (Nat.toB256 1)) s.currentTarget = sto b s.currentTarget :=
    (funext (sto_afterSload s a _ s.currentTarget)).trans same
  rw [loaded,same,stack] at final
  rw [ret,(List.cons.inj final).1]
  rfl

end Blanc.Lift.FlatSafeOwner

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- The target may be empty. Only its old epoch is needed. -/
def TargetEpoch (c : Codec) (s : Sevm) (b : Devm) (m : Agile.State) : Prop :=
  headEpoch.read (groupWords c (words s b) (cdw s 36)) =
    (m.ledger.current.base.book (cdw s 36)).epoch

theorem digest_law {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (input : RowInput s x.row (cdw s 4) x.ptr) (free : Allocated input.mem digestSpace)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g)) :
    x.digest.toNat = modelHash s c m g := by
  obtain ⟨f,ptr,frame⟩ := input.result fork call.signer free
  have room := frame.fields.2.2
  rw [← ptr] at room
  obtain ⟨_,_,_,run,stack⟩ := x.hash
  have result := digest_bytes fork room call.signer call.group run
  dsimp only at result
  have same : sto x.row s.currentTarget = words s b :=
    funext (sto_of_stor (congrFun x.same) s.currentTarget)
  rw [stack,same] at result
  have corr := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  simp only [rep.credential,row,Option.map_some] at corr
  have plan : words s b 1 = c.plan m.ledger.current.base.era := by
    rw [← rep.plan]
    simp only [planHash,Field.read,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.reduceMul]
    exact (Nat.mod_eq_of_lt (sto_lt ..)).symm
  have ep : oldEpoch (words s b) (cdw s 36) = (m.ledger.current.base.book (cdw s 36)).epoch := by
    unfold TargetEpoch at target
    simp only [headEpoch,Field.read,groupWords,groups,hash,era,atOffset,Nat.mul_zero,Nat.pow_zero,
      Nat.div_one,Nat.reduceMul] at target
    exact target
  rw [(List.cons.inj result).1,plan,ep,corr.2.2.1,toNat_toB256']
  exact Nat.mod_eq_of_lt (B256.toNat_lt _)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.digest_bytes
#print axioms Blanc.Lift.FlatSafeOwner.digest_law
