import FlatV.ConfigProfile

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G u : Nat} {tag : B256} {S : List B256}

/-- The PUSH32 in the implementation agrees with the profile format hash. -/
private theorem format : profileFormat =
    0x7f7a00e7ae5a6c99296db107e69aa9e54d4d531f2b58190337ceb99b5278bf3f := by decide +kernel

private theorem encode {profile : Profile} (room : Room M free (256+u)) (outside : f+192 ≤ free)
    (atProfile : ProfileAt M f profile)
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+free) :: Nat.toB256 f :: Nat.toB256 profileFormat ::
      tag :: S) M G) t_35d1_c148 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (free+256) :: S) m gas ∧ Room m free (256+u) ∧
      kec (m.read (free+32) 224).1 = profileHash profile := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨lower,a,r,dep,dr,params,one,ha,hd⟩ := atProfile
  unfold mword at a r dep dr params one
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,a,r,dep,dr,params,one,
    Nat.add_comm 32 free,Nat.add_assoc,Nat.reduceAdd] at eq
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  rw [read_224]
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,← List.append_assoc,profileHash,kec_toU8]

private theorem length (free : Nat) :
    Nat.toB256 (2^256 + (2^256 + (free+256) - free) % 2^256 - 32) = Nat.toB256 224 := by
  rw [show 2^256 + (2^256 + (free+256) - free) % 2^256 - 32 = 2^256 + 224 by omega, ← toB256_mod]
  rfl

theorem hash (_fork : CoveredFork s.benvStat.fork) (room : Room M (f+192) (256+u))
    (atProfile : ProfileAt M f (proposed s))
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: tag :: S) M G) t_1408_c136 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (profileHash (proposed s)) :: S) m gas ∧ Space m u := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,enc,p⟩ := call (k := 148) (by decide) rfl p
  onorm at enc
  rw [fp] at enc
  onorm at enc
  rw [← format] at enc
  have moved : ProfileAt (M.read 64 32).2 f (proposed s) := by
    obtain ⟨l,a,r,d,t,k,b,h,g⟩ := atProfile
    exact ⟨l,a,r,d,t,k,b,h,g⟩
  obtain ⟨_,_,rfl,⟨wf',fp',lo',hi'⟩,word⟩ := encode (M := (M.read 64 32).2) (free := f+192) (u := u)
    ⟨by mem_disch,fp,lo,hi⟩ le_rfl moved enc
  ow at p
  okec at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp'] at eq
  onorm at eq
  have size := length (f+192)
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 (f+192)] at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,word] at eq
  cases eq
  refine ⟨_,_,rfl,f+192+256,by mem_disch,?_,by omega,by omega⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Config
