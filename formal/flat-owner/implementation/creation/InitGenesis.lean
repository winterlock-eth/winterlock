import FlatV.InitHash
import FlatV.InitArgs

/-! `FlatOwner._genesis`: era 1's plan hash, group 0's head after the
bootstrap write, the registration context and row 0's stamp, all computed
from the genesis key with the constant genesis profile. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps read128 read160)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/-- `keccak256(abi.encode(plan))` for `Plan(era, row, profile, material)`. -/
def planWord (era row profile material : Nat) :=
  Hk (be 32 era ++ be 32 row ++ be 32 profile ++ be 32 material)

/- The compiler loads the genesis profile ID from code into scratch word 0
(CODECOPY, then MLOAD) and restores that word afterwards. At each place:
`ric_next`, `ri_codecopy`, `ow`, `rw [code]`, `mem_simp`. -/

/-- `_genesisPlan(material)`: the plan struct and its ABI encoding. -/
theorem genesisPlan (code : Constant s) {material : Nat} (room : Room M f (288+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 material :: tag :: S) M G) t_089c_c26 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (planWord 1 0 Flat.Storage.lsfId material) :: S) m gas ∧
      Room m (f+288) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  obtain ⟨_,copy,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_codecopy copy
  ow at p
  onorm at p
  rw [code] at p
  mem_simp at p
  onorm at p
  mem_simp at p
  onorm at p
  simp only [List.set] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  rw [show 160+(f+128) = 32+128+(f+128) by omega] at p
  have q := plain (k := 128) (n := n) (f := f+128) (p := p)
  obtain ⟨m,gas,eq,r,keep⟩ := q ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  refine ⟨m,gas,?_,by simpa only [show f+128+(32+128) = f+288 by omega] using r,?_⟩
  · rw [eq]
    simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,read_extend,Nat.add_assoc,
      Nat.reduceAdd,← toU8_append, kec_toU8, ← List.append_assoc,planWord]
  intro i l u
  rw [keep i l (by omega)]
  unfold mword
  mem_simp

theorem shift (f a : Nat) : ∀ k, a + (f + k) = f + (a + k) := fun _ => by omega

def writeTag : Nat := 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff

/-- The bootstrap write's encoding: the write tag, an empty prior head
(digest, epoch and count zero), target row 0 and the root key. -/
def writeBytes (profile material : Nat) : List Nat :=
  be 32 writeTag ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 0 ++
    be 32 profile ++ be 32 material ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 3

theorem read352 (m : Mem) (i : Nat) :
    (m.read i 352).1 = (m.read i 32).1 ++ ((m.read (i+32) 32).1 ++ ((m.read (i+64) 32).1 ++
      ((m.read (i+96) 32).1 ++ ((m.read (i+128) 32).1 ++ ((m.read (i+160) 32).1 ++
      ((m.read (i+192) 32).1 ++ ((m.read (i+224) 32).1 ++ ((m.read (i+256) 32).1 ++
      ((m.read (i+288) 32).1 ++ (m.read (i+320) 32).1))))))))) := by
  rw [show (352:Nat) = 32+320 from rfl,read_split,show (320:Nat) = 32+288 from rfl,read_split,
    show (288:Nat) = 32+256 from rfl,read_split,show (256:Nat) = 32+224 from rfl,read_split,
    show (224:Nat) = 32+192 from rfl,read_split,show (192:Nat) = 32+160 from rfl,read_split,
    show (160:Nat) = 32+128 from rfl,read_split,show (128:Nat) = 32+96 from rfl,read_split,
    show (96:Nat) = 32+64 from rfl,read_split,show (64:Nat) = 32+32 from rfl,read_split]

theorem writeEncode {pos key profile material : Nat} (wf : Mem.Wf M)
    (sep : key + 192 ≤ pos) (hi : pos + 352 < 2^256)
    (k0 : mword M key = Nat.toB256 profile) (k1 : mword M (key+32) = Nat.toB256 material)
    (k2 : mword M (key+64) = Nat.toB256 0) (k3 : mword M (key+96) = Nat.toB256 0)
    (k4 : mword M (key+128) = Nat.toB256 0) (k5 : mword M (key+160) = Nat.toB256 3)
    (run : SFunc.Run prog s (St b (Nat.toB256 pos :: Nat.toB256 key :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 writeTag :: tag :: S) M G) t_0a52_c27 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (pos+352) :: S) m gas ∧ Mem.Wf m ∧
      (∀ i, i + 32 ≤ pos → mword m i = mword M i) ∧
      (m.read pos 352).1 = toU8 (writeBytes profile material) := by
  unfold mword at k0 k1 k2 k3 k4 k5
  have p := run.cut
  ow at p
  settle p
  simp only [show 160 + key = key + 160 by omega,k0,k1,k2,k3,k4,k5] at p
  settle p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  settle p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,by mem_disch,?_,?_⟩
  · intro i h
    unfold mword
    mem_simp
  rw [read352]
  simp (disch := mem_disch) only [read_write_word,read_write_disj,read_extend,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,writeBytes,← List.append_assoc]

/-- `_root(plan)` encoded as the six words of `FlatOwner.Key`. -/
def rootBytes (profile material : Nat) : List Nat :=
  be 32 profile ++ be 32 material ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 3

theorem read192 (m : Mem) (i : Nat) :
    (m.read i 192).1 = (m.read i 32).1 ++ ((m.read (i+32) 32).1 ++ ((m.read (i+64) 32).1 ++
      ((m.read (i+96) 32).1 ++ ((m.read (i+128) 32).1 ++ (m.read (i+160) 32).1)))) := by
  rw [show (192:Nat) = 32+160 from rfl,read_split,
    show (160:Nat) = 32+128 from rfl,read_split,show (128:Nat) = 32+96 from rfl,read_split,
    show (96:Nat) = 32+64 from rfl,read_split,show (64:Nat) = 32+32 from rfl,read_split]

/-- The ABI encoding of the root key (`abi.encode` of a `Key` in memory). -/
theorem keyEncode {pos key profile material : Nat} (wf : Mem.Wf M)
    (sep : key + 192 ≤ pos) (hi : pos + 192 < 2^256)
    (k0 : mword M key = Nat.toB256 profile) (k1 : mword M (key+32) = Nat.toB256 material)
    (k2 : mword M (key+64) = Nat.toB256 0) (k3 : mword M (key+96) = Nat.toB256 0)
    (k4 : mword M (key+128) = Nat.toB256 0) (k5 : mword M (key+160) = Nat.toB256 3)
    (run : SFunc.Run prog s (St b (Nat.toB256 pos :: Nat.toB256 key :: tag :: S) M G) t_09f7_c24 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (pos+192) :: S) m gas ∧ Mem.Wf m ∧
      (∀ i, i + 32 ≤ pos → mword m i = mword M i) ∧
      (m.read pos 192).1 = toU8 (rootBytes profile material) := by
  unfold mword at k0 k1 k2 k3 k4 k5
  have p := run.cut
  ow at p
  settle p
  simp only [show 160 + key = key + 160 by omega,k0,k1,k2,k3,k4,k5] at p
  settle p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,by mem_disch,?_,?_⟩
  · intro i h
    unfold mword
    mem_simp
  rw [read192]
  simp (disch := mem_disch) only [read_write_word,read_write_disj,read_extend,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,rootBytes,← List.append_assoc]

/-- Group 0's head digest after the bootstrap write. -/
def headWord (material : Nat) := Hk (writeBytes Flat.Storage.lsfId material)

/-- The registration context of the bootstrap write: the domain of era 1's
plan, target row 0 and the head after the write (epoch 0, one write). -/
def contextWord (s : Sevm) (material : Nat) :=
  Hk (be 32 (domainWord s (planWord 1 0 Flat.Storage.lsfId material)) ++ be 32 0 ++
    be 32 (headWord material) ++ be 32 0 ++ be 32 1)

/-- Row 0's genesis stamp: `Registration.bind(0, Link(context, fact(Bootstrap, profile), 0))`. -/
def stampWord (s : Sevm) (material : Nat) :=
  bindHash 0 (contextWord s material) (factHash 0 Flat.Storage.lsfId) 0

/-- `_genesis(material)` returns the stamp, the context, the head pointer
and the plan hash, and leaves all memory below the free pointer intact. -/
theorem genesis (fork : CoveredFork s.benvStat.fork) (code : Constant s) {material : Nat}
    (room : Room M f (2144+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 material :: tag :: S) M G) t_0563_c15 (.returned d)) :
    stampWord s material ≠ 0 ∧ ∃ m gas,
      d = St b (Nat.toB256 (stampWord s material) :: Nat.toB256 (contextWord s material) ::
        Nat.toB256 (f+512) :: Nat.toB256 (planWord 1 0 Flat.Storage.lsfId material) :: S) m gas ∧
      Room m (f+2144) n ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  settle p
  obtain ⟨_,copy,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_codecopy copy
  ow at p
  onorm at p
  rw [code] at p
  settle p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 26) (by decide) rfl p
  obtain ⟨m1,_,rfl,⟨wf1,fp1,_,_⟩,k1⟩ := genesisPlan (f := f+224) (n := 2144-224-288+n) code
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ call
  have era1 := k1 (f+96) (by omega) (by omega)
  have row1 := k1 (f+128) (by omega) (by omega)
  have prof1 := k1 (f+160) (by omega) (by omega)
  have mat1 := k1 (f+192) (by omega) (by omega)
  have h0 := k1 f (by omega) (by omega)
  have h1 := k1 (f+32) (by omega) (by omega)
  have h2 := k1 (f+64) (by omega) (by omega)
  unfold mword at era1 row1 prof1 mat1 h0 h1 h2
  mem_simp at era1 row1 prof1 mat1 h0 h1 h2
  ow at p
  onorm at p
  rw [fp1] at p
  settle p
  simp only [show 64 + (f+96) = f+160 by omega,show 96 + (f+96) = f+192 by omega,prof1,mat1,
    Nat.add_assoc,Nat.reduceAdd] at p
  settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 27) (by decide) rfl p
  obtain ⟨m2,_,rfl,wf2,below2,enc⟩ := writeEncode (pos := f+1024) (key := f+800)
    (profile := Flat.Storage.lsfId) (material := material) (by mem_disch) (by omega) (by omega)
    (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
    (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp) call
  have fp2 := below2 64 (by omega)
  unfold mword at fp2
  mem_simp at fp2
  ow at p
  onorm at p
  rw [fp2] at p
  settle p
  have len : Nat.toB256 (2^256 + (f + 1024 + 352) - (f + 992)) + ~~~Nat.toB256 31 = Nat.toB256 352 := by
    rw [show 2^256 + (f + 1024 + 352) - (f + 992) = 2^256 + 384 by omega,← toB256_mod]
    decide
  simp only [Nat.reducePow] at len
  simp only [len,Nat.sub_self] at p
  settle p
  okec at p
  ow at p
  settle p
  rw [← read_split,show (32:Nat) + 320 = 352 from rfl,show 32 + (f+992) = f+1024 by omega,enc,
    kec_toU8] at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 28) (by decide) rfl p
  obtain ⟨m3,_,rfl,⟨wf3,fp3,_,_⟩,k3⟩ := domain (f := f+1376) (n := 2144-1376-160+n) fork
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ call
  have hd := k3 (f+512) (by omega) (by omega)
  have he := k3 (f+544) (by omega) (by omega)
  have hw := k3 (f+576) (by omega) (by omega)
  unfold mword at hd he hw
  mem_simp at hd he hw
  ow at p
  onorm at p
  rw [fp3] at p
  settle p
  simp only [Nat.add_assoc,Nat.reduceAdd,fp3,hd,he,hw] at p
  settle p
  have len2 : Nat.toB256 (2^256 + (2^256 + (192 + (f+1536)) - (f+1536)) % 2^256 - 32) = Nat.toB256 160 := by
    rw [show 2^256 + (2^256 + (192 + (f+1536)) - (f+1536)) % 2^256 - 32 = 2^256 + 160 by omega,← toB256_mod]
    rfl
  simp only [Nat.reducePow] at len2
  simp only [len2] at p
  settle p
  okec at p
  ow at p
  settle p
  simp only [shift f 32,shift f 64,shift f 96,shift f 192,Nat.reduceAdd] at p
  simp (disch := mem_disch) only [read160,read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at p
  have prof3 : (m3.read (f+160) 32).1.toB256 = Nat.toB256 Flat.Storage.lsfId := by
    have a := k3 (f+160) (by omega) (by omega)
    have c := below2 (f+160) (by omega)
    unfold mword at a c
    mem_simp at a c
    rw [a,c]
    exact prof1
  simp only [prof3] at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 16) (by decide) rfl p
  obtain ⟨nzf,m4,_,rfl,⟨wf4,fp4,_,_⟩,k4⟩ := fact (f := f+1824) (n := 2144-1824-128+n)
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ call
  have ctx4 := k4 (f+1728) (by omega) (by omega)
  unfold mword at ctx4
  mem_simp at ctx4
  ow at p
  settle p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 29) (by decide) rfl p
  obtain ⟨nzs,m5,_,rfl,⟨wf5,fp5,_,_⟩,k5⟩ := bind (f := f+1952) (n := 2144-1952-192+n)
    ⟨by mem_disch,by mem_simp; rw [fp4,show f+1824+128 = f+1952 by omega],by omega,by omega⟩ (by omega)
    (by unfold mword; mem_simp; exact ctx4) (by unfold mword; mem_simp; rfl)
    (by unfold mword; mem_simp; rfl) call
  ow at p
  settle p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨nzs,m5,_,rfl,⟨wf5,by rw [fp5],by omega,by omega⟩,?_⟩
  intro i l u
  have e5 := k5 i l (by omega)
  have e4 := k4 i l (by omega)
  have e3 := k3 i l (by omega)
  have e2 := below2 i (by omega)
  have e1 := k1 i l (by omega)
  unfold mword at e5 e4 e3 e2 e1 ⊢
  mem_simp at e5 e4 e3 e2 e1
  rw [e5,e4,e3,e2,e1]

end Blanc.Lift.Init.Member
