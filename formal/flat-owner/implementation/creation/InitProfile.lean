import FlatV.InitCalls
import Local.Interop
import FlatV.ConfigProfile

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {tag flag z : B256}
    {S : List B256} {p : Profile} {r : Seg}

private def Verdict (b : Devm) (M : Mem) (S : List B256) (r : Seg) (P : Prop) : Prop :=
  ∃ c m gas x, r = .done (.returned (St c (x :: S) m gas)) ∧
    c.state = b.state ∧ Mem.Wf m ∧ m.data = M.data ∧ (x ≠ 0 → P)

private theorem verdict {c : Devm} {m : Mem} {gas : Nat} {x : B256} {P : Prop}
    (eq : r = .done (.returned (St c (x :: S) m gas)))
    (state : c.state = b.state) (wf : Mem.Wf m) (data : m.data = M.data)
    (ok : x ≠ 0 → P) : Verdict b M S r P :=
  ⟨_,_,_,_,eq,state,wf,data,ok⟩

private theorem mask {x : Nat} (h : x < 2^160) :
    0xffffffffffffffffffffffffffffffffffffffff &&& x = x := by
  change (2^160-1) &&& x = x
  rw [Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt h]

private theorem dep (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fields : Config.ProfileAt M 384 p)
    (run : SFunc.RunCut cert.prog s [] (St b (flag :: z :: Nat.toB256 384 :: tag :: S) M G)
      t_02a4_c3 r) :
    Verdict b M S r (flag ≠ 0 ∧ DepMatches b (Nat.toB256 p.dependency)
      (Nat.toB256 p.dependencyRuntime)) := by
  have addr := fields.dependency
  have code := fields.dependencyRuntime
  have hd := fields.dependencyBound
  simp only [mword,Nat.reduceAdd] at addr code
  ow at run
  obrto run with good
  swap
  · ow at run
    obtain ⟨_,eq⟩ := ric_ret run
    exact ⟨_,_,_,_,eq,rfl,wf,rfl,fun ne => (ne (eqCheck_ne_zero good)).elim⟩
  ow at run
  rcases ric_branch run with ⟨nonzero,_,run⟩ | ⟨zero,_,run⟩
  · ow at run
    obtain ⟨_,step,run⟩ := ric_next run
    obtain ⟨_,rfl⟩ := ri_extcodesize fork step
    ow at run
    obrto run with sized
    swap
    · ow at run
      obtain ⟨_,run⟩ := ric_jump (by decide) rfl run
      ow at run
      obtain ⟨_,eq⟩ := ric_ret run
      exact ⟨_,_,_,_,eq,temporalAccountAccessBase_state ..,by mem_disch,rfl,
        fun ne => (sized (eqCheck_ne_zero ne)).elim⟩
    ow at run
    obtain ⟨_,step,run⟩ := ric_next run
    obtain ⟨_,_,state,rfl⟩ := hash_step step
    ow at run
    obtain ⟨_,run⟩ := ric_jump (by decide) rfl run
    ow at run
    obtain ⟨_,eq⟩ := ric_ret run
    simp only [List.set,read_snd,read_extend] at eq
    have same := state.trans (temporalAccountAccessBase_state ..)
    refine verdict eq same ?_ ?_ ?_
    · exact (((wf.extend _ _).extend _ _).extend _ _).extend _ _
    · simp only [Mem.extend]
    intro ne
    have result := eqCheck_ne_zero ne
    have size := eqCheck_eq_zero sized
    have nz := eqCheck_eq_zero nonzero
    onorm at result size nz
    rw [hash_warm] at result
    simp only [read_snd,read_extend,addr,code] at result size nz
    onorm at result size nz
    simp only [mask hd] at result size nz
    refine ⟨eqCheck_eq_zero good,.inr ⟨?_,code_matches ?_ result⟩⟩
    · onorm; omega
    · onorm; exact size
  ow at run
  obtain ⟨_,eq⟩ := ric_ret run
  simp only [List.set,read_snd] at eq
  refine verdict eq rfl (by mem_disch) (by simp only [Mem.extend]) ?_
  intro ne
  have hash := eqCheck_ne_zero ne
  have zero := eqCheck_ne_zero zero
  onorm at hash zero
  simp only [read_extend,addr,code] at hash zero
  onorm at hash zero
  rw [mask hd] at zero
  refine ⟨eqCheck_eq_zero good,.inl ⟨?_,?_⟩⟩
  · onorm; omega
  · onorm; exact hash

private theorem keep {m : Mem} (eq : m.data = M.data) (i : Nat) : mword m i = mword M i := by
  unfold mword
  rw [read_fst,read_fst,eq]

private theorem transport {m : Mem} (fields : Config.ProfileAt M 384 p)
    (eq : m.data = M.data) : Config.ProfileAt m 384 p := by
  obtain ⟨l,a,r,d,h,t,o,ha,hd⟩ := fields
  exact ⟨l,(keep eq _).trans a,(keep eq _).trans r,(keep eq _).trans d,(keep eq _).trans h,
    (keep eq _).trans t,(keep eq _).trans o,ha,hd⟩

private theorem checkProfile (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fields : Config.ProfileAt M 384 p)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 384 :: tag :: S) M G) t_027a_c8 (.returned d)) :
    Verdict b M S (.done (.returned d)) (ProfileMatches b p) := by
  have addr := fields.adapter
  have code := fields.runtime
  have ha := fields.adapterBound
  simp only [mword,Nat.reduceAdd] at addr code
  have q := run.cut
  ow at q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,rfl⟩ := ri_extcodesize fork step
  ow at q
  obrto q with sized
  swap
  · obtain ⟨_,_,_,_,eq,state,wf',data,ok⟩ :=
      dep fork (run := q) (by mem_disch) (transport fields (by simp only [Mem.read,Mem.extend]))
    simp only [Mem.read,Mem.extend] at data
    exact ⟨_,_,_,_,eq,state.trans (temporalAccountAccessBase_state ..),wf',data,
      fun ne => (sized (eqCheck_ne_zero (ok ne).1)).elim⟩
  ow at q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,_,eq,rfl⟩ := hash_step step
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,rfl⟩ := ri_eq step
  obtain ⟨_,_,_,_,result,state,wf',data,ok⟩ :=
    dep fork (run := q) (by mem_disch) (transport fields (by simp only [Mem.read,Mem.extend]))
  have same := eq.trans (temporalAccountAccessBase_state ..)
  simp only [Mem.read,Mem.extend] at data
  refine ⟨_,_,_,_,result,state.trans same,wf',data,?_⟩
  intro ne
  have result := eqCheck_ne_zero (ok ne).1
  have size := eqCheck_eq_zero sized
  onorm at result size
  rw [hash_warm] at result
  simp only [read_snd,read_extend,addr,code] at result size
  onorm at result size
  simp only [mask ha] at result size
  refine ⟨code_matches ?_ result,dep_transport same (ok ne).2⟩
  onorm
  exact size


private theorem pass {x : B256}
    (q : SFunc.RunCut cert.prog s [] (St b [x,Nat.toB256 pk,Nat.toB256 384,Nat.toB256 pk,
      Nat.toB256 384,FlatProxy.implementation] M G) t_0046_c1 (.done (.halted d))) :
    x = 0 ∧ pk ≠ 0 ∧ ∃ gas,SFunc.RunCut cert.prog s [] (St b [Nat.toB256 pk,Nat.toB256 384,
      Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M gas) t_006d_c2 (.done (.halted d)) := by
  ow at q
  obrto q with h
  swap
  · ow at q
    obr q with good
    exact (h (eqCheck_ne_zero good)).elim
  ow at q
  obr q with good
  exact ⟨h,by intro eq; apply eqCheck_eq_zero (eqCheck_ne_zero good); rw [eq]; rfl,_,q⟩

private theorem format : profileFormat =
    0x7f7a00e7ae5a6c99296db107e69aa9e54d4d531f2b58190337ceb99b5278bf3f := by decide +kernel

private theorem encodeProfile (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 576)
    (fields : Config.ProfileAt M 384 p)
    (q : SFunc.RunCut cert.prog s [] (St b [Nat.toB256 pk,Nat.toB256 384,
      Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M G) t_006d_c2 (.done (.halted d))) :
    ∃ m gas, Mem.Wf m ∧ mword m 64 = Nat.toB256 832 ∧ Config.ProfileAt m 384 p ∧
      SFunc.RunCut cert.prog s [] (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,
        Nat.toB256 384,Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] m gas)
        t_0110_c9 (.done (.halted d)) := by
  obtain ⟨lo,a,rt,de,dr,params,one,ha,hd⟩ := fields
  simp only [mword,Nat.reduceAdd] at fp a rt de dr params one
  ow at q
  okec at q
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  onorm at q
  simp only [fp,List.set] at q
  onorm at q
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp,a,rt,de,dr,params,one] at q
  onorm at q
  have masked : (2^160-1) &&& p.adapter = p.adapter := by
    rw [Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt ha]
  simp only [Nat.reducePow,Nat.reduceSub] at masked
  simp (disch := mem_disch) only [masked,read_write_disj,read_write_word,
    toB256_toU8_be,toNat_toB256',Nat.reducePow,Nat.reduceMod,read_extend,← format] at q
  simp (disch := mem_disch) only [read_224,read_extend,read_write_word,read_write_disj,
    Nat.reduceAdd,← toU8_append,← List.append_assoc,kec_toU8] at q
  refine ⟨_,_,?_,?_,?_,q⟩
  · mem_disch
  · unfold mword
    mem_simp
  refine ⟨lo,?_,?_,?_,?_,?_,?_,ha,hd⟩
  all_goals unfold mword; mem_simp
  · exact a
  · exact rt
  · exact de
  · exact dr
  · exact params
  · exact one

theorem profile (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 576) (fields : Config.ProfileAt M 384 p)
    (run : SFunc.RunCut cert.prog s [] (St b [Nat.toB256 pk,Nat.toB256 384,
      FlatProxy.implementation] M G) t_002e_c0 (.done (.halted d))) :
    p.oneTime = false ∧ pk ≠ 0 ∧ ProfileMatches b p ∧
    ∃ c m gas, c.state = b.state ∧ c.logs = b.logs ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 832 ∧
      Config.ProfileAt m 384 p ∧
      SFunc.RunCut cert.prog s [] (St c [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,
        Nat.toB256 384,Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] m gas)
        t_0110_c9 (.done (.halted d)) := by
  ow at run
  obrto run with h
  swap
  · exact (h (pass run).1).elim
  have reuse : p.oneTime = false := by
    have one := fields.oneTime
    simp only [mword,Nat.reduceAdd] at one
    onorm at h
    rw [one] at h
    cases hp : p.oneTime
    · rfl
    rw [hp,ite_eq_left rfl] at h
    exact (show Nat.toB256 1 ≠ 0 by decide) h |>.elim
  ow at run
  obtain ⟨_,_,a,q⟩ := Member.call (k := 8) (by decide) rfl run
  have logs := Member.silent (k:=8) (by decide) rfl a
  obtain ⟨c,m,_,_,eq,same,wf',data,ok⟩ := checkProfile fork (run := a)
    (by mem_disch) (transport fields (by simp only [Mem.read,Mem.extend]))
  cases eq
  obtain ⟨_,q⟩ := ric_dest q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,rfl⟩ := ri_iszero step
  obtain ⟨flag,nz,_,q⟩ := pass q
  simp only [Mem.read,Mem.extend] at data
  obtain ⟨_,_,wf'',fp',fields',q⟩ := encodeProfile wf' ((keep data 64).trans fp)
    (transport fields data) q
  exact ⟨reuse,nz,ok (eqCheck_eq_zero flag),c,_,_,same,logs,wf'',fp',fields',q⟩

end Blanc.Lift.Init.Member
