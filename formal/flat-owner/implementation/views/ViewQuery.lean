import FlatV.ViewEncoder
import FlatV.Select

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def rowSelector : Nat := 0x49dd8510

theorem id_decode (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
    t_2d1b_c74 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 4) :: S) M g ∧ cdw s 4 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl,h1⟩

/-- Exact bytes for every successful rowAt call, including stale rows. -/
theorem rowAt (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = rowSelector)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 < 2^128 ∧ d.getStor = b.getStor ∧
      d.output = abiRow (lookupData (sto b s.currentTarget) (cdw s 4)) := by
  unfold rowSelector at sel
  have preserved := Routes.view_storage image fresh fork run (by rw [sel]; decide)
  obtain ⟨fn,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  ow at p
  rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
  · onorm at bad
    omega
  iterate 2
    ow at p
    rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
    swap
    · onorm at bad
      omega
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 74) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,hn⟩ := id_decode dec
  ow at p
  obtain ⟨_,u,x,p⟩ := call (k := 75) (by decide) rfl p
  obtain ⟨_,i,stack,frame,_,_⟩ := rowLookup (f := 128) (n := 288) fork
    ⟨by mem_disch,by mem_simp,by decide,by decide⟩ hn x
  rw [St.self stack rfl] at p
  ow at p
  obtain ⟨_,_,enc,p⟩ := call (k := 76) (by decide) rfl p
  onorm at enc
  simp only [List.set,frame.room.free] at enc
  have high := frame.room.high
  obtain ⟨encoded,free,bytes⟩ := encode
    (frame.scratch (wf_read frame.room.wf 64 32) (by intros; rfl)) (widths _ _) enc
  rw [St.self encoded rfl] at p
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  rw [free] at out
  onorm at out
  have length : (2^256 + (i+608) - (i+320)) % 2^256 = 288 := by omega
  simp only [Nat.reducePow] at length
  rw [length] at out
  exact ⟨hn,preserved,out.trans bytes⟩

def historySelector : Nat := 0x6976cb67

theorem historyRoot (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = historySelector)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 < 2^128 ∧ d.getStor = b.getStor ∧
      d.output = toU8 (be 32 (sto b s.currentTarget (mapSlot (cdw s 4) 7))) := by
  unfold historySelector at sel
  have hS := fork.shanghaiOnwards
  have preserved := Routes.view_storage image fresh fork run (by rw [sel]; decide)
  obtain ⟨fn,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
  swap
  · onorm at bad
    omega
  iterate 2
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
    · onorm at bad
      omega
  iterate 2
    ow at p
    obrto p with miss
    swap
    · onorm at miss
      omega
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 74) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,hn⟩ := id_decode dec
  ow at p
  okec at p
  onorm at p
  simp (disch := mem_disch) only [read_64,read_write_disj,read_write_word,← toU8_append,kec_toU8] at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  mem_simp at out
  onorm at out
  mem_simp at out
  onorm at out
  mem_simp at out
  exact ⟨hn,preserved,out⟩

end Blanc.Lift.FlatSafeOwner.Views
