import FlatV.RowLookup

/-! The retirement digest: `retireDigest(signer, group, deadline)` =
`_statement(RetireGroup, signer, keccak(abi.encode(group, head(group).epoch, deadline)))`,
with `_statementOf` hashing the domain, the operation, the signer, the signer row's
stamp and the body. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `head(group)`: `_head(era(), group)`. -/
theorem headPubRun {group f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (4384+n))
    (hg : group < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 group :: tag :: S) M G) t_0f90_c89 (.returned d)) :
    ∃ a m g hp fe, a.state = b.state ∧ d = St a (Nat.toB256 hp :: S) m g ∧
      HeadIn m f fe hp (headWords (sto b s.currentTarget) (genesisMaterial s b)
        (eraWord (sto b s.currentTarget)) group) ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 4384 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have ep := eraWord_pos (sto b s.currentTarget)
  have p := run.cut
  ow at p
  mnorm [fp, List.set] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 112) (by decide) rfl p
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 172) (by decide) rfl p
  obtain ⟨a2,m2,g2,hp,fe,sa2,rfl,hin,r2,l2,u2,k2⟩ :=
    headRun (f := f+96) (n := n) fork ⟨by mem_disch, by mem_simp, by omega, by omega⟩ ep.2 hg e
  clear e
  rw [sto_state sa1, genesisMaterial_state sa1] at hin
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨a2,m2,gas,hp,fe,sa2.trans sa1,rfl,{hin with lo := by have := hin.lo; omega},
    r2,by omega,by omega,?_⟩
  refine Keeps.thenKeep ?_ k2 (by omega)
  intro i lo hi
  unfold mword
  mem_simp

/-- `planHash()`: the stored plan hash once an era has begun, else the genesis plan. -/
def planWord (s : Sevm) (b : Devm) : Nat :=
  if sto b s.currentTarget 0 % 2^64 = 0 then genesisPlanOf (genesisMaterial s b)
  else sto b s.currentTarget 1

theorem planRun {f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (288+n))
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_0400_c113 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ d = St a (Nat.toB256 (planWord s b) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 288 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  mnorm [mask64] at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    mnorm [] at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    simp only [flag_eq_zero] at h
    refine ⟨_,M,gas,f,by simp only [loadState],St.congrStack ?_,⟨wf,fp,lo,by omega⟩,le_refl _,by omega,
      fun _ _ _ => rfl⟩
    simp only [List.set, planWord, sto_state (loadState s b _), Nat.reducePow, h, ite_false]
  · simp only [ne_eq, flag_eq_zero, not_not] at h
    ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 142) (by decide) rfl p
    obtain ⟨a1,m1,_,sa1,sc1,rfl⟩ := genesisMaterialRun fork wf e
    clear e
    ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 185) (by decide) rfl p
    obtain ⟨m2,_,r2,k2,rfl⟩ := genesisPlanRun (n := n) (sc1.room ⟨wf,fp,lo,hi⟩) e
    clear e
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have sa : a1.state = b.state := sa1.trans (loadState _ _ _)
    refine ⟨a1,m2,gas,f+288,sa,St.congrStack ?_,r2,by omega,by omega,
      Keeps.thenKeep sc1.keeps k2 (le_refl f)⟩
    have gl := Nat.mod_eq_of_lt (genesisMaterial_lt s b)
    simp only [Nat.reducePow] at gl
    simp only [List.set, planWord, Nat.reducePow, h, ite_true, genesisMaterial_state sa1, genesisMaterial_load, gl]

/-- `_domain()`. -/
theorem domainRun {f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (448+n))
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_391f_c199 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ d = St a (Nat.toB256 (domainWord s (planWord s b % 2^256)) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 448 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 113) (by decide) rfl p
  obtain ⟨a1,m1,_,f1,sa1,rfl,r1,l1,u1,k1⟩ := planRun (n := 160+n) fork ⟨wf,fp,lo,by omega⟩ e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 203) (by decide) rfl p
  obtain ⟨m2,_,r2,k2,rfl⟩ := domainOfRun r1 e
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  exact ⟨a1,m2,gas,f1+160,sa1,rfl,r2,by omega,by omega,k1.thenKeep k2 l1⟩

/-- The `Op` range check of the statement encoder (Panic 0x21 from 7 on). -/
theorem opCheckRun {op : Nat} (hop : op < 7)
    (run : SFunc.Run prog s (St b (Nat.toB256 op :: tag :: S) M G) t_48ef_c211 (.returned d)) :
    ∃ g, d = St b S M g := by
  have p := run.cut
  ow at p
  obrto p with h
  · onorm at h
    exact absurd hop h
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    exact ⟨gas,rfl⟩

/-- `_statementOf(op, signer, stamp, body)`. -/
def statementWord (s : Sevm) (plan op signer stamp body : Nat) : Nat :=
  Hk (be 32 (domainWord s plan) ++ be 32 op ++ be 32 (signer % 2^128) ++ be 32 stamp ++ be 32 body)

theorem statementOfRun {op signer stamp body f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (640+n)) (hop : op < 7)
    (run : SFunc.Run prog s (St b (Nat.toB256 body :: Nat.toB256 stamp :: Nat.toB256 signer ::
      Nat.toB256 op :: tag :: S) M G) t_37b5_c192 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧
      d = St a (Nat.toB256 (statementWord s (planWord s b % 2^256) op (signer % 2^256) (stamp % 2^256)
        (body % 2^256)) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 640 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 199) (by decide) rfl p
  obtain ⟨a1,m1,_,f1,sa1,rfl,r1,l1,u1,k1⟩ := domainRun (n := 192+n) fork ⟨wf,fp,lo,by omega⟩ e
  clear e
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  have hi1 := r1.high
  ow at p
  mnorm [fp1] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 210) (by decide) rfl p
  have q := e.cut
  clear e
  simp only [List.set] at q
  ow at q
  obtain ⟨_,_,e,q⟩ := enter (k := 211) (by decide) rfl q
  obtain ⟨_,rfl⟩ := opCheckRun hop e
  clear e
  ow at q
  obtain ⟨gas,eq⟩ := ric_ret q
  cases eq
  ow at p
  mnorm [fp1, mask128, List.set] at p
  okec at p
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  mnorm [fp1, List.set] at eq
  simp only [show ∀ k, 32 + (f1 + k) = f1 + (32 + k) from fun k => by omega, Nat.add_comm 32 f1,
    Nat.reduceAdd, and128] at eq
  enclen f1 192 at eq
  simp (disch := mem_disch) only [read160, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at eq
  cases eq
  refine ⟨a1,_,gas,f1+192,sa1,St.congrStack ?_,⟨by mem_disch,?_,by omega,by omega⟩,by omega,by omega,?_⟩
  · have e1 : be 32 (stamp % 2^256) = be 32 stamp := be_mod 32 stamp
    have e2 : be 32 (body % 2^256) = be 32 body := be_mod 32 body
    unfold statementWord
    rw [e1, e2]
    simp only [Nat.reducePow]
  · mem_simp
  · refine k1.thenKeep ?_ l1
    intro i a h
    unfold mword
    mem_simp

theorem planWord_state {a : Devm} (h : a.state = b.state) : planWord s a = planWord s b := by
  unfold planWord
  rw [sto_state h, genesisMaterial_state h]

theorem rowView_state {a : Devm} {z : Nat} (h : a.state = b.state) : rowView s a z = rowView s b z := by
  unfold rowView rawRow genesisData storedEpoch
  rw [sto_state h, genesisMaterial_state h]

/-- `_statement(op, signer, body)`, entered by a jump or a call: the signer row's stamp
from `rowAt`, then `_statementOf`. -/
theorem statementCut {op signer body f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (8832+n)) (hop : op < 7) (hs : signer < 2^128)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 body :: Nat.toB256 signer :: Nat.toB256 op :: tag :: S) M G)
      t_1d05_c128 (Seg.done (.returned d))) :
    ∃ a m g fe, a.state = b.state ∧
      d = St a (Nat.toB256 (statementWord s (planWord s b % 2^256) op signer
        ((rowView s b signer).stamp % 2^256) (body % 2^256)) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 8832 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := p0
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 100) (by decide) rfl p
  obtain ⟨a1,m1,_,x,y,f1,sa1,rfl,at1,r1,l1,u1,k1⟩ := rowLookup (n := 640+n) fork ⟨wf,fp,lo,by omega⟩ hs e
  clear e
  have st := at1.stamp
  unfold mword at st
  have h1 := at1.hi
  have h2 := r1.high
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  ow at p
  mnorm [Nat.add_comm 32 x, st] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 192) (by decide) rfl p
  obtain ⟨a2,m2,_,f2,sa2,rfl,r2,l2,u2,k2⟩ :=
    statementOfRun (n := n) fork ⟨by mem_disch, by mem_simp; exact fp1, lo1, by omega⟩ hop e
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨a2,m2,gas,f2,sa2.trans sa1,St.congrStack ?_,r2,by omega,by omega,?_⟩
  · rw [planWord_state sa1, Nat.mod_eq_of_lt (show signer < 2^256 by omega)]
    rfl
  · refine k1.thenKeep (Keeps.thenKeep ?_ k2 (le_refl _)) l1
    intro i a h
    unfold mword
    mem_simp

/-- The signed body of a group retirement: `keccak(abi.encode(group, head(group).epoch, deadline))`. -/
def retireBody (s : Sevm) (b : Devm) (group deadline : Nat) : Nat :=
  let w := sto b s.currentTarget
  Hk (be 32 (group % 2^64) ++
    be 32 ((headWords w (genesisMaterial s b) (eraWord w) group).epoch % 2^64) ++ be 32 (deadline % 2^64))

/-- `retireDigest(signer, group, deadline)`. -/
def retireDigestWord (s : Sevm) (b : Devm) (signer group deadline : Nat) : Nat :=
  statementWord s (planWord s b % 2^256) 3 signer ((rowView s b signer).stamp % 2^256)
    (retireBody s b group deadline)

theorem digest_bytes {signer group deadline f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384+n)) (hs : signer < 2^128) (hg : group < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 deadline :: Nat.toB256 group :: Nat.toB256 signer :: tag :: S) M G)
      t_0a28_c105 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧
      d = St a (Nat.toB256 (retireDigestWord s b signer group deadline) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 16384 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 89) (by decide) rfl p
  obtain ⟨a1,m1,_,hp,f1,sa1,rfl,hin,r1,l1,u1,k1⟩ := headPubRun (n := 11904+n) fork ⟨wf,fp,lo,by omega⟩ hg e
  clear e
  have ep := hin.epoch
  have hh := hin.hi
  have hl := hin.lo
  have h2 := r1.high
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  unfold mword at ep
  ow at p
  mnorm [Nat.add_comm 32 hp, ep, fp1] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 165) (by decide) rfl p
  have q := e.cut
  clear e
  ow at q
  mnorm [fp1, mask64, List.set] at q
  simp only [show 96 + (32 + f1) = f1 + 128 by omega,
    show ∀ k, 32 + (f1 + k) = f1 + (32 + k) from fun k => by omega, Nat.reduceAdd] at q
  simp only [Nat.add_comm 32 f1] at q
  enclen f1 128 at q
  okec at q
  onorm at q
  simp (disch := mem_disch) only [read_96, read_write_word, read_write_disj, read_extend,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at q
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  obtain ⟨a3,m3,_,f3,sa3,rfl,r3,l3,u3,k3⟩ :=
    statementCut (f := f1+128) (n := 2944+n) fork ⟨by mem_disch, by mem_simp, by omega, by omega⟩ (by decide) hs q
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨a3,m3,gas,f3,sa3.trans sa1,St.congrStack ?_,⟨r3.wf,r3.free,r3.low,by have := r3.high; omega⟩,
    by omega,by omega,?_⟩
  · have e1 := Nat.mod_mod_of_dvd ((headWords (sto b s.currentTarget) (genesisMaterial s b)
      (eraWord (sto b s.currentTarget)) group).epoch) (show 2^64 ∣ 2^256 by decide)
    have e2 := Nat.mod_mod_of_dvd deadline (show 2^64 ∣ 2^256 by decide)
    have e3 := Nat.mod_eq_of_lt hg
    simp only [Nat.reducePow] at e1 e2 e3
    simp only [List.set, planWord_state sa1, rowView_state sa1, e1, e2, Hk_mod, retireDigestWord, retireBody,
      Nat.reducePow, e3]
  · refine k1.thenKeep (Keeps.thenKeep ?_ k3 (by omega)) l1
    intro i a h
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner
