import FlatV.ConfigCopy

/-! `Profiles.id` on a memory profile (entry 183): `abi.encode(FORMAT, p)` at the free
pointer (entry 206) and its Keccak hash (the shared tail at 0x147f). -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The PUSH32 in the implementation agrees with the profile format hash. -/
private theorem format : profileFormat =
    0x7f7a00e7ae5a6c99296db107e69aa9e54d4d531f2b58190337ceb99b5278bf3f := by decide +kernel

private theorem encode {q : Profile} {ptr fr n : Nat} (room : Room M fr (256+n)) (outside : ptr+192 ≤ fr)
    (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+fr) :: Nat.toB256 ptr :: Nat.toB256 profileFormat ::
      tag :: S) M G) t_4878_c206 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (fr+256) :: S) m gas ∧ Room m fr (256+n) ∧ Keeps M m fr ∧
      kec (m.read (fr+32) 224).1 = profileHash q := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨lower,_,a,r,dep,dr,params,one,ha,hd⟩ := at_
  unfold mword at a r dep dr params one
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,a,r,dep,dr,params,one,
    Nat.add_comm 32 fr,Nat.add_assoc,Nat.reduceAdd] at eq
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · mem_simp
    exact fp
  · intro i x y
    unfold mword
    mem_simp
  rw [read_224]
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,← List.append_assoc,profileHash,kec_toU8]

private theorem length (free : Nat) :
    Nat.toB256 (2^256 + (2^256 + (free+256) - free) % 2^256 - 32) = Nat.toB256 224 := by
  rw [show 2^256 + (2^256 + (free+256) - free) % 2^256 - 32 = 2^256 + 224 by omega, ← toB256_mod]
  rfl

/-- `p.id()` for the memory profile at `ptr`, which lies below the free pointer. -/
theorem hash {q : Profile} {ptr fr n : Nat} (room : Room M fr (256+n)) (above : ptr + 192 ≤ fr)
    (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: tag :: S) M G) t_16f9_c183 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 (profileHash q) :: S) m g ∧ Room m (fr+256) n ∧ Keeps M m fr := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,enc,p⟩ := cfgEnter (k := 206) (by decide) rfl p
  onorm at enc
  rw [fp] at enc
  onorm at enc
  rw [← format] at enc
  have sc : Scratch M (M.read 64 32).2 := (Scratch.refl wf).read 64 32
  obtain ⟨_,_,rfl,⟨wf',fp',lo',hi'⟩,keep,word⟩ := encode (M := (M.read 64 32).2) (fr := fr) (n := n)
    (sc.room ⟨wf,fp,lo,hi⟩) above (at_.scratch sc) enc
  clear enc
  ow at p
  okec at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp'] at eq
  onorm at eq
  have size := length fr
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 fr] at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,word] at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
  · refine (sc.keeps).thenKeep (Keeps.thenKeep keep ?_ (le_refl _)) (le_refl _)
    intro i x y
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Config
