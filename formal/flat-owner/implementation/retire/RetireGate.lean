import FlatV.ProfileMemory
import OwnerEvm.ReturnWord
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- At most three row allocations and a six-word profile. -/
def managerSpace := 3 * 320 + 192

def Good (d : Devm) := ∃ x xs, d.stack = x :: xs ∧ x ≠ 0

theorem Good.ne {x : B256} (h : Good d) (st : d.stack = x :: S) : x ≠ 0 := by
  obtain ⟨_,_,a,n⟩ := h
  rw [st] at a
  exact (List.cons.inj a).1.symm ▸ n

/-- Actual execution of the compiled profile-presence check. -/
def Present (s : Sevm) (b : Devm) (ptr : B256) (m : Mem) : Prop :=
  ∃ g t tail post, SFunc.Run prog s (St b (ptr :: t :: tail) m g) t_14bd_c101 (.returned post) ∧ Good post

def profileImage (s : Sevm) (b : Devm) (m : Mem) (p : B256) (k : Nat) :=
  let w := sto b s.currentTarget
  let mask := 2^160-1
  let m := m.write 64 (p + Nat.toB256 192).toBytes
  let m := m.write p.toNat (Nat.toB256 (mask &&& w k)).toBytes
  let m := m.write (p + Nat.toB256 32).toNat (Nat.toB256 (w (k+1))).toBytes
  let m := m.write (p + Nat.toB256 64).toNat (Nat.toB256 (mask &&& w (k+2))).toBytes
  let m := m.write (p + Nat.toB256 96).toNat (Nat.toB256 (w (k+3))).toBytes
  let m := m.write (p + Nat.toB256 128).toNat (Nat.toB256 (w (k+4))).toBytes
  m.write (p + Nat.toB256 160).toNat (Nat.toB256 (if ¬(255 &&& w (k+5)) % 2^256 = 0 then 1 else 0)).toBytes

theorem profileRoom {f n : Nat} (room : Room M f (192+n)) (s : Sevm) (b : Devm) (k : Nat) :
    Room (profileImage s b M (Nat.toB256 f) k) (f+192) n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold profileImage
  onorm
  refine ⟨by mem_disch,?_,by omega,by omega⟩
  mem_simp

theorem keptWord {m : Mem} {i : Nat}
    (keep : MemKeep (St b S m G) d) : mword d.memory i = mword m i := by
  unfold mword
  rw [read_fst,read_fst,keep.1]
  rfl

theorem keptRoom {m : Mem} {f n : Nat}
    (keep : MemKeep (St b S m G) d) (room : Room m f n) : Room d.memory f n := by
  refine ⟨?_,(keptWord keep).trans room.free,room.low,room.high⟩
  unfold Mem.Wf
  rw [keep.1]
  exact Nat.le_trans room.wf keep.2

/-- The witness keeps the code state and allocator evidence at the
actual profile load. Equal storage alone cannot determine account code. -/
def Observed (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  ∃ u m f, u.state = b.state ∧ Room m f 192 ∧
    Present s u (Nat.toB256 f) (profileImage s b m (Nat.toB256 f) (mapSlot id 4))

private theorem loadState (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).state = b.state := by
  unfold afterSload
  split <;> rfl

private theorem observed {f id n : Nat} {test zero : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (test :: zero :: Nat.toB256 id :: tag :: S) M G)
      t_101e_c17 (.done (.returned d))) (ok : Good d) (space : Room M f (192+n)) : Observed s b id ∧ Room d.memory (f+192) n ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run
  ow at p
  okec at p
  ow at p
  obtain ⟨after,Y,_,_,len,⟨gas,pr⟩,st,p⟩ := capture (k := 101) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have good : Good after := ⟨flag,_,st,ok.ne (St.stack ..)⟩
  onorm at pr
  simp only [scratch] at pr
  obtain ⟨wf,fp,lo,hi⟩ := space
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at pr
  constructor
  · refine ⟨_,_,f,?_,?_,_,_,_,_,pr,good⟩
    · simp only [loadState]
    refine ⟨by mem_disch,?_,lo,by omega⟩
    mem_simp
    exact fp
  rw [St.memory]
  refine ⟨keptRoom (presence_memory pr) ?_,?_⟩
  swap
  · intro i l u
    rw [keptWord (presence_memory pr)]
    unfold mword
    onorm
    mem_simp
  onorm
  refine ⟨by mem_disch,?_,by omega,by omega⟩
  mem_simp

structure Gate (s : Sevm) (b : Devm) (id : Nat) : Prop where
  admitted : sto b s.currentTarget (mapSlot id 5) % 2^64 = sto b s.currentTarget 0 % 2^64
  unretired : sto b s.currentTarget (mapSlot id 6) % 256 = 0

def Active (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  Gate s b id ∧ Observed s b id

theorem active_frame {f id n : Nat} (space : Room M f (192+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_0fde_c54 (.returned d))
    (ok : Good d) : Active s b id ∧ Room d.memory (f+192) n ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obrto p with h
  · ow at p
    okec at p
    ow at p
    obrto p with h2
    · onorm at h h2
      simp only [scratch] at h h2
      rw [Nat.and_comm, and_64] at h
      rw [Nat.and_comm, and_8] at h2
      onorm at p
      obtain ⟨wf,fp,lo,hi⟩ := space
      obtain ⟨obs,remaining,keep⟩ := observed (f := f) (n := n) fork p ok (by
        refine ⟨by mem_disch,?_,lo,hi⟩
        mem_simp
        exact fp)
      refine ⟨?_,remaining,?_⟩
      swap
      · intro i l u
        rw [keep i l u]
        unfold mword
        mem_simp
      refine ⟨⟨by omega,by omega⟩,?_⟩
      obtain ⟨u,m,a,eq,room,checked⟩ := obs
      refine ⟨u,m,a,?_,room,?_⟩
      · simp only [eq,loadState]
      · simp only [profileImage,sto_afterSload] at checked
        exact checked
    · ow at p
      obtain ⟨_,eq⟩ := ric_ret p
      cases eq
      exact (ok.ne (St.stack ..) (eqCheck_ne_zero h2)).elim
  · ow at p
    obrto p with h2
    · exact (h h2).elim
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact (ok.ne (St.stack ..) (eqCheck_ne_zero h)).elim

theorem active_gate {id n : Nat} (space : Space M (192+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_0fde_c54 (.returned d))
    (ok : Good d) : Active s b id ∧ Space d.memory n := by
  obtain ⟨_,room⟩ := space
  obtain ⟨gate,ready,_⟩ := active_frame room fork run ok
  exact ⟨gate,_,ready⟩

end Blanc.Lift.FlatSafeOwner
