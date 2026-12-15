import FlatV.BuildCheck

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile} {P : Outcome → Prop}

private theorem profileTag : Bytes.toB256
    [0x7f,0x7a,0x00,0xe7,0xae,0x5a,0x6c,0x99,0x29,0x6d,0xb1,0x07,0xe6,0x9a,0xa9,0xe5,
      0x4d,0x4d,0x53,0x1f,0x2b,0x58,0x19,0x03,0x37,0xce,0xb9,0x9b,0x52,0x78,0xbf,0x3f]
      = Nat.toB256 profileFormat := by
  have format : profileFormat =
      0x7f7a00e7ae5a6c99296db107e69aa9e54d4d531f2b58190337ceb99b5278bf3f := by decide +kernel
  rw [format]
  rfl

private theorem addressMask {x : Nat} (bound : x < 2^160) :
    (((Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat) - Bytes.toB256 [1]) &&&
      Nat.toB256 x) = Nat.toB256 x := by
  change Nat.toB256 (2^160-1) &&& Nat.toB256 x = Nat.toB256 x
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt bound]

private theorem dependencyMask {x : Nat} (bound : x < 2^160) :
    (Nat.toB256 x &&& ((Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat) -
      Bytes.toB256 [1])) = Nat.toB256 x := by
  change Nat.toB256 x &&& Nat.toB256 (2^160-1) = Nat.toB256 x
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),and_low_mask,Nat.mod_eq_of_lt bound]

private theorem stepRead {i k w : Nat} (wf : Mem.Wf M)
    (ok : i = k ∨ i + 32 ≤ k ∨ k + 32 ≤ i) :
    ((M.write k (Nat.toB256 w).toBytes).read i 32).1 =
      if i = k then toU8 (be 32 w) else (M.read i 32).1 := by
  split
  · subst i; exact read_write_word wf _ _
  · apply read_write_disj wf
    rw [B256.length_toBytes]
    exact ok.resolve_left (by assumption)

local macro "word_region" : tactic => `(tactic|
  first
  | decide
  | (repeat' first | with_reducible assumption | with_reducible apply Mem.Wf.write) <;> done)

local macro "read_region" : tactic => `(tactic|
  simp (disch := word_region) only [stepRead,Nat.reduceEqDiff,↓reduceIte,
    Nat.reduceAdd,toB256_toU8_be])

private theorem runProfile {o : Outcome} {m1 m2 m3 m4 m5 m6 m7 m8 m9 : Mem}
    (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fp : mword M 64 = Nat.toB256 576)
    (ha : p.adapter < 2^160) (hd : p.dependency < 2^160)
    (write1 : M.write 608 (Nat.toB256 profileFormat).toBytes = m1)
    (size1 : m1.size = 640)
    (read1 : mword m1 384 = Nat.toB256 p.adapter)
    (write2 : m1.write 640 (Nat.toB256 p.adapter).toBytes = m2)
    (size2 : m2.size = 672)
    (read2 : mword m2 416 = Nat.toB256 p.runtime)
    (write3 : m2.write 672 (Nat.toB256 p.runtime).toBytes = m3)
    (size3 : m3.size = 704)
    (read3 : mword m3 448 = Nat.toB256 p.dependency)
    (write4 : m3.write 704 (Nat.toB256 p.dependency).toBytes = m4)
    (size4 : m4.size = 736)
    (read4 : mword m4 480 = Nat.toB256 p.dependencyRuntime)
    (write5 : m4.write 736 (Nat.toB256 p.dependencyRuntime).toBytes = m5)
    (size5 : m5.size = 768)
    (read5 : mword m5 512 = Nat.toB256 p.parameters)
    (write6 : m5.write 768 (Nat.toB256 p.parameters).toBytes = m6)
    (size6 : m6.size = 800)
    (read6 : mword m6 544 = Nat.toB256 0)
    (write7 : m6.write 800 (Nat.toB256 0).toBytes = m7)
    (size7 : m7.size = 832)
    (read7 : mword m7 64 = Nat.toB256 576)
    (write8 : m7.write 576 (Nat.toB256 224).toBytes = m8)
    (size8 : m8.size = 832)
    (write9 : m8.write 64 (Nat.toB256 832).toBytes = m9)
    (size9 : m9.size = 832)
    (len : mword m9 576 = Nat.toB256 224)
    (digest : Bytes.keccak (m9.read 608 224).1 = Nat.toB256 (profileHash p))
    (done : SFunc.RunExact prog s (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,
        Nat.toB256 384,Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] m9 G) t_0110_c9 o) :
    SFunc.RunExact prog s (St b (primary pk) M (G+432)) t_006d_c2 o := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  unfold primary
  owalk 6
  refine rx_mloadN (v := Nat.toB256 576) (M := M) (i' := 64) rfl size (by decide) (by decide) fp (by wroom) ?_
  refine rx_push profileTag (by wroom) ?_
  owalk 7
  try simp only [List.set]
  refine rx_mstoreN (i' := 608) (M' := m1) (c := 9) rfl size rfl write1 ?_
  ostep
  refine rx_mloadN (v := Nat.toB256 p.adapter) (M := m1) (i' := 384) rfl size1 (by decide) (by decide) read1 (by wroom) ?_
  owalk 7
  refine rx_and (addressMask ha) (by wroom) ?_
  owalk 3
  try simp only [List.set]
  refine rx_mstoreN (i' := 640) (M' := m2) (c := 6) rfl size1 rfl write2 ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.runtime) (M := m2) (i' := 416) rfl size2 (by decide) (by decide) read2 (by wroom) ?_
  owalk 7
  try simp only [List.set]
  refine rx_mstoreN (i' := 672) (M' := m3) (c := 6) rfl size2 rfl write3 ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.dependency) (M := m3) (i' := 448) rfl size3 (by decide) (by decide) read3 (by wroom) ?_
  refine rx_and (dependencyMask hd) (by wroom) ?_
  owalk 7
  try simp only [List.set]
  refine rx_mstoreN (i' := 704) (M' := m4) (c := 7) rfl size3 rfl write4 ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.dependencyRuntime) (M := m4) (i' := 480) rfl size4 (by decide) (by decide) read4 (by wroom) ?_
  owalk 7
  try simp only [List.set]
  refine rx_mstoreN (i' := 736) (M' := m5) (c := 6) rfl size4 rfl write5 ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.parameters) (M := m5) (i' := 512) rfl size5 (by decide) (by decide) read5 (by wroom) ?_
  owalk 3
  try simp only [List.set]
  refine rx_mstoreN (i' := 768) (M' := m6) (c := 6) rfl size5 rfl write6 ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 0) (M := m6) (i' := 544) rfl size6 (by decide) (by decide) read6 (by wroom) ?_
  owalk 5
  try simp only [List.set]
  refine rx_mstoreN (i' := 800) (M' := m7) (c := 6) rfl size6 rfl write7 ?_
  owalk 5
  refine rx_mloadN (v := Nat.toB256 576) (M := m7) (i' := 64) rfl size7 (by decide) (by decide) read7 (by wroom) ?_
  owalk 6
  try simp only [List.set]
  refine rx_mstoreN (i' := 576) (M' := m8) (c := 3) rfl size7 rfl write8 ?_
  owalk 2
  try simp only [List.set]
  refine rx_mstoreN (i' := 64) (M' := m9) (c := 3) rfl size8 rfl write9 ?_
  ostep
  refine rx_mloadN (v := Nat.toB256 224) (M := m9) (i' := 576) rfl size9 (by decide) (by decide) len (by wroom) ?_
  owalk 3
  refine rx_keccakN (v := Nat.toB256 (profileHash p)) (M := m9) (i' := 608) (sz' := 224) (c := 72) rfl rfl size9
    (by decide) (by decide) rfl digest (by wroom) ?_
  owalk 5
  exact rx_jump rfl done

/-- The constructor commits to the six fields read by its presence checks. -/
theorem build_hash (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 576)
    (fields : Config.ProfileAt M 384 p) (reuse : p.oneTime = false)
    (tail : ∀ m : Mem, m.size = 832 → Mem.Wf m → mword m 64 = Nat.toB256 832 →
      Config.ProfileAt m 384 p →
      Reaches prog s (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,
        Nat.toB256 384,Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] m G) t_0110_c9 P) :
    Reaches prog s (St b (primary pk) M (G+432)) t_006d_c2 P := by
  obtain ⟨lo,a,rt,de,dr,params,one,ha,hd⟩ := fields
  simp only [mword,Nat.reduceAdd] at fp a rt de dr params one
  let m1 := M.write 608 (Nat.toB256 profileFormat).toBytes
  have size1 : m1.size = 640 := by
    unfold m1
    rw [Mem.size_write_word_at,size]; rfl
  have read1 : mword m1 384 = Nat.toB256 p.adapter := by
    unfold mword m1
    read_region
    exact a
  let m2 := m1.write 640 (Nat.toB256 p.adapter).toBytes
  have size2 : m2.size = 672 := by
    unfold m2
    rw [Mem.size_write_word_at,size1]; rfl
  have read2 : mword m2 416 = Nat.toB256 p.runtime := by
    unfold mword m2 m1
    read_region
    exact rt
  let m3 := m2.write 672 (Nat.toB256 p.runtime).toBytes
  have size3 : m3.size = 704 := by
    unfold m3
    rw [Mem.size_write_word_at,size2]; rfl
  have read3 : mword m3 448 = Nat.toB256 p.dependency := by
    unfold mword m3 m2 m1
    read_region
    exact de
  let m4 := m3.write 704 (Nat.toB256 p.dependency).toBytes
  have size4 : m4.size = 736 := by
    unfold m4
    rw [Mem.size_write_word_at,size3]; rfl
  have read4 : mword m4 480 = Nat.toB256 p.dependencyRuntime := by
    unfold mword m4 m3 m2 m1
    read_region
    exact dr
  let m5 := m4.write 736 (Nat.toB256 p.dependencyRuntime).toBytes
  have size5 : m5.size = 768 := by
    unfold m5
    rw [Mem.size_write_word_at,size4]; rfl
  have read5 : mword m5 512 = Nat.toB256 p.parameters := by
    unfold mword m5 m4 m3 m2 m1
    read_region
    exact params
  let m6 := m5.write 768 (Nat.toB256 p.parameters).toBytes
  have size6 : m6.size = 800 := by
    unfold m6
    rw [Mem.size_write_word_at,size5]; rfl
  have read6 : mword m6 544 = Nat.toB256 0 := by
    unfold mword m6 m5 m4 m3 m2 m1
    read_region
    simpa only [reuse,Bool.false_eq_true,↓reduceIte] using one
  let m7 := m6.write 800 (Nat.toB256 0).toBytes
  have size7 : m7.size = 832 := by
    unfold m7
    rw [Mem.size_write_word_at,size6]; rfl
  have read7 : mword m7 64 = Nat.toB256 576 := by
    unfold mword m7 m6 m5 m4 m3 m2 m1
    read_region
    exact fp
  let m8 := m7.write 576 (Nat.toB256 224).toBytes
  have size8 : m8.size = 832 := by
    unfold m8
    rw [Mem.size_write_word_at,size7]; rfl
  let m9 := m8.write 64 (Nat.toB256 832).toBytes
  have size9 : m9.size = 832 := by
    unfold m9
    rw [Mem.size_write_word_at,size8]; rfl
  have len : mword m9 576 = Nat.toB256 224 := by
    unfold mword m9 m8 m7 m6 m5 m4 m3 m2 m1
    read_region
  have preimage : (m9.read 608 224).1 = toU8 (be 32 profileFormat ++
      be 32 p.adapter ++ be 32 p.runtime ++ be 32 p.dependency ++ be 32 p.dependencyRuntime ++
      be 32 p.parameters ++ be 32 0) := by
    unfold m9 m8 m7 m6 m5 m4 m3 m2 m1
    simp (disch := word_region) only [read_224,stepRead,Nat.reduceEqDiff,↓reduceIte,
      Nat.reduceAdd,← toU8_append,← List.append_assoc]
  have digest : Bytes.keccak (m9.read 608 224).1 = Nat.toB256 (profileHash p) := by
    simp only [keccak_eq,preimage,kec_toU8,profileHash,reuse,Bool.false_eq_true,↓reduceIte]
  have fp9 : mword m9 64 = Nat.toB256 832 := by
    unfold mword m9 m8 m7 m6 m5 m4 m3 m2 m1
    read_region
  have fields9 : Config.ProfileAt m9 384 p := by
    refine ⟨lo,?_,?_,?_,?_,?_,?_,ha,hd⟩
    all_goals unfold mword m9 m8 m7 m6 m5 m4 m3 m2 m1; read_region; with_reducible assumption
  obtain ⟨o,q,done⟩ := tail m9 size9
    (by unfold m9 m8 m7 m6 m5 m4 m3 m2 m1; word_region) fp9 fields9
  refine ⟨o,q,?_⟩
  exact runProfile (p := p) fork size fp ha hd rfl size1 read1 rfl size2 read2 rfl size3 read3
    rfl size4 read4 rfl size5 read5 rfl size6 read6 rfl size7 read7 rfl size8 rfl size9 len digest done

end Blanc.Lift.Init.Member
