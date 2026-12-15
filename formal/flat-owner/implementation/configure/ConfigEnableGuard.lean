import FlatV.ConfigArgs
import FlatV.ConfigCopy

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Edit
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G id : Nat} {tag : B256} {S : List B256}

private theorem matchesProfile {profile : Profile}
    (fork : CoveredFork s.benvStat.fork) (bound : f+192 < 2^256) (fields : ProfileAt M f profile)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: tag :: S) M G) t_159a_c102 (.returned d))
    (ok : Good d) : ProfileMatches b profile := by
  obtain ⟨_,code,dep⟩ := presence_run fork run ok
  have addr {x : Nat} {p : B256} (hx : x < 2^160) (h : mword M p.toNat = Nat.toB256 x) :
      addrWord M p = Nat.toB256 x := by
    rw [addrWord,h,and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
      Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt hx]
  have atOff (i : Nat) (hi : i ≤ 192) : (Nat.toB256 f + Nat.toB256 i).toNat = f+i := by
    onorm
  have read : mword M (Nat.toB256 f).toNat = Nat.toB256 profile.adapter := by
    rw [toNat_toB256',Nat.mod_eq_of_lt (by omega : f < 2^256)]
    exact fields.adapter
  rw [addr (p := Nat.toB256 f) fields.adapterBound read,
    atOff 32 (by decide),fields.runtime] at code
  rw [addr (p := Nat.toB256 f + Nat.toB256 64) fields.dependencyBound (by rw [atOff 64 (by decide)]; exact fields.dependency),
    atOff 96 (by decide),fields.dependencyRuntime] at dep
  exact ⟨code,dep⟩

private theorem passed {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_05ce_c3 (.done (.returned d))) : flag = 0 := by
  ow at p
  obr p with ok
  exact eqCheck_ne_zero ok

/-- An enable must be fresh in the current era and the supplied profile
must pass the code-presence check before the mapping is written. -/
theorem enableGuard (fork : CoveredFork s.benvStat.fork) (space : Space M 50000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_0590_c85 (.done (.returned d))) :
    sto b s.currentTarget (mapSlot id 5) % 2^64 ≠ sto b s.currentTarget 0 % 2^64 ∧
      ∃ observed u m gas, observed.getStor = b.getStor ∧ ProfileMatches observed (proposed s) ∧
        u.getStor = b.getStor ∧ u.logs = b.logs ∧ Space m 40000 ∧
        SFunc.RunCut prog s [] (St u (Nat.toB256 id :: (args s ++ tag :: S)) m gas)
          t_0605_c3 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨free,wf,fp,lo,hi⟩ := space
  ow at p
  okec at p
  ow at p
  obrto p with fresh
  swap
  · exact (fresh (passed p)).elim
  constructor
  · onorm at fresh
    simp only [scratch,mask64] at fresh
    omega
  unfold args at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 135) (by decide) rfl p
  onorm at a
  obtain ⟨ptr,m,_,rfl,room,fields,_⟩ := Config.copy (u := 40000) (run := a)
    ⟨free,by mem_disch,by mem_simp; exact fp,lo,by omega⟩
  ow at p
  obtain ⟨after,Y,gas,same,len,⟨_,check⟩,stack,p⟩ := capture (k := 102) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obr p with ok
  have good : Good after := ⟨flag,_,stack,eqCheck_eq_zero (eqCheck_ne_zero ok)⟩
  have high := room.high
  have matchCode := matchesProfile fork (by omega) fields check good
  refine ⟨_,after,_,_,?_,matchCode,same.trans ?_,?_,⟨_,keptRoom (presence_memory check) room⟩,p⟩
  case refine_3 =>
    have stable := silentCall (k := 102) (by decide) rfl check
    simpa only [afterSload_logs] using stable
  all_goals funext a; simp only [afterSload_getStor]

end Blanc.Lift.FlatSafeOwner.Config
