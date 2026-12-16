import FlatV.RowEra
import FlatV.DigestHash
import FlatV.Registration

/-! The hashes of the computed genesis (`FlatOwner._genesis`) and the
registration helpers they share with the edits: plan hash, domain, the
write digest, the context, `Registration.fact` and `Registration.bind`. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `keccak256(abi.encode(Plan(1, 0, LSF, material)))`. -/
def genesisPlanOf (pk : Nat) : Nat :=
  Hk (be 32 1 ++ be 32 0 ++ be 32 Flat.Storage.lsfId ++ be 32 pk)

theorem genesisPlanOf_mod (pk : Nat) :
    genesisPlanOf pk % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      genesisPlanOf pk := Hk_mod _

theorem genesisPlanRun {pk f n : Nat} (room : Room M f (288+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 pk :: tag :: S) M G) t_1400_c185 (.returned d)) :
    ∃ m g, Room m (f+288) n ∧ Keeps M m f ∧
      d = St b (Nat.toB256 (genesisPlanOf (pk % 2^256)) :: S) m g := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  onorm at eq
  freeptr fp at eq
  enclen (f+128) 160 at eq
  simp only [List.set] at eq
  simp only [Nat.add_comm 32 (f+128), Nat.add_assoc, Nat.reduceAdd] at eq
  simp (disch := mem_disch) only [read128, read_extend, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at eq
  cases eq
  refine ⟨_,gas,⟨by mem_disch,?_,by omega,by omega⟩,?_,St.congrStack ?_⟩
  · mem_simp
    congr 1
    omega
  · intro i a h
    unfold mword
    mem_simp
  · unfold genesisPlanOf Flat.Storage.lsfId
    rw [show (2:Nat)^256 = 256^32 by rfl, be_mod]

/-- `Registration.fact(role, profile)`: the hash is never zero. -/
theorem factRun {role profile f n : Nat} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 profile :: Nat.toB256 role :: tag :: S) M G)
      t_1a62_c135 (.returned d)) :
    ∃ m g, Room m (f+128) n ∧ Keeps M m f ∧
      d = St b (Nat.toB256 (Edit.factHash (role % 2^256) (profile % 2^256)) :: S) m g := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 198) (by decide) rfl p
  have q := e.cut
  ow at q
  obtain ⟨_,_,e2,q⟩ := enter (k := 211) (by decide) rfl q
  have r := e2.cut
  ow at r
  obrto r with h
  · exact (SFunc.RunCutP.false_of_noOk r (by decide)).elim
  ow at r
  obtain ⟨_,eq⟩ := ric_ret r
  cases eq
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  cases eq
  ow at p
  okec at p
  ow at p
  obrto p with h2
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  onorm at eq
  freeptr fp at eq
  simp only [Nat.add_comm 32 f, Nat.add_comm 64 (f+32), Nat.add_assoc, Nat.reduceAdd] at eq
  enclen f 128 at eq
  simp only [List.set] at eq
  simp (disch := mem_disch) only [read_96, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at eq
  cases eq
  refine ⟨_,gas,⟨by mem_disch,?_,by omega,by omega⟩,?_,St.congrStack ?_⟩
  · mem_simp
  · intro i a h
    unfold mword
    mem_simp
  · unfold Edit.factHash
    rw [show (2:Nat)^256 = 256^32 by rfl, be_mod, be_mod]

/-- `Registration.bind(prior, link)` with the link's three words at `lp`. -/
theorem bindRun {prior lp ctx auth extra f n : Nat} (room : Room M f (192+n)) (hl : lp + 96 ≤ f)
    (h1 : mword M lp = Nat.toB256 ctx) (h2 : mword M (lp+32) = Nat.toB256 auth)
    (h3 : mword M (lp+64) = Nat.toB256 extra)
    (run : SFunc.Run prog s (St b (Nat.toB256 lp :: Nat.toB256 prior :: tag :: S) M G)
      t_38c9_c201 (.returned d)) :
    ∃ m g, Room m (f+192) n ∧ Keeps M m f ∧
      d = St b (Nat.toB256 (Edit.bindHash (prior % 2^256) ctx auth extra) :: S) m g := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold mword at h1 h2 h3
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  okec at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  onorm at eq
  freeptr fp at eq
  simp only [h1, h2, h3, Nat.add_comm 32 f, Nat.add_comm 64 f] at eq
  enclen f 192 at eq
  simp only [List.set] at eq
  simp (disch := mem_disch) only [read160, read_extend, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at eq
  cases eq
  refine ⟨_,gas,⟨by mem_disch,?_,by omega,by omega⟩,?_,St.congrStack ?_⟩
  · mem_simp
    rw [Nat.add_comm]
  · intro i a h
    unfold mword
    mem_simp
  · unfold Edit.bindHash
    rw [show (2:Nat)^256 = 256^32 by rfl, be_mod]

/-- Group 0's genesis write digest: `keccak256(abi.encode(WRITE, 0, 0, 0, 0, _root(plan)))`. -/
def genesisHeadOf (pk : Nat) : Nat :=
  Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++ be 32 0 ++ be 32 0 ++
    be 32 0 ++ be 32 0 ++ be 32 Flat.Storage.lsfId ++ be 32 pk ++ be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 3)

theorem genesisHeadOf_mod (pk : Nat) :
    genesisHeadOf pk % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      genesisHeadOf pk := Hk_mod _

theorem genesisHead_fold (pk : Nat) :
    Hk (be 32 18977713897499323358455105735027597015829572680288084066191009222921981499903 ++ be 32 0 ++
      be 32 0 ++ be 32 0 ++ be 32 0 ++
      be 32 30239745624282438488979168818193008881187595442418327910742686187122955096769 ++ be 32 pk ++
      be 32 0 ++ be 32 0 ++ be 32 0 ++ be 32 3) = genesisHeadOf pk := rfl

/-- `keccak256(abi.encode(domain, target, Head(digest, epoch, writes)))`. -/
def contextWord (domain target digest epoch count : Nat) :=
  Hk (be 32 domain ++ be 32 target ++ be 32 digest ++ be 32 epoch ++ be 32 count)

def genesisContextOf (s : Sevm) (pk : Nat) : Nat :=
  contextWord (domainWord s (genesisPlanOf pk)) 0 (genesisHeadOf pk) 0 1

/-- Row 0's genesis registration stamp. -/
def genesisStampOf (s : Sevm) (pk : Nat) : Nat :=
  Edit.bindHash 0 (genesisContextOf s pk) (Edit.factHash 0 Flat.Storage.lsfId) 0

/-- `_genesis` up to the domain: plan hash and group 0's genesis head in memory. -/
theorem genesisFirst {pk f n : Nat} (room : Room M f (4096+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 pk :: tag :: S) M G) t_1fe5_c143 (.returned d)) :
    ∃ m g, Room m (f+1376) (2720+n) ∧ Keeps M m f ∧
      mword m (f+512) = Nat.toB256 (genesisHeadOf pk) ∧ mword m (f+544) = Nat.toB256 0 ∧
      mword m (f+576) = Nat.toB256 1 ∧ mword m (f+160) = Nat.toB256 Flat.Storage.lsfId ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 14464 :: Nat.toB256 (genesisPlanOf (pk % 2^256)) ::
        Nat.toB256 8522 :: Nat.toB256 (f+96) :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (f+512) ::
        Nat.toB256 (genesisPlanOf (pk % 2^256)) :: Nat.toB256 pk :: tag :: S) m g)
        (SFunc.callNext 203 t_214a_c143) (.done (.returned d)) := by
  have wf := room.wf
  have fp := room.free
  have lo := room.low
  have hi := room.high
  have p := run.cut
  ow at p
  freeptr fp at p
  obtain ⟨_,_,e,p⟩ := enter (k := 185) (by decide) rfl p
  simp only [List.set] at e
  obtain ⟨m1,g1,r1,k1,hd⟩ := genesisPlanRun (f := f+224) (n := 3584+n)
    ⟨by mem_disch, by mem_simp, by omega, by omega⟩ e
  have a0 := k1 f (by omega) (by omega)
  have a1 := k1 (f+32) (by omega) (by omega)
  have a2 := k1 (f+64) (by omega) (by omega)
  have a3 := k1 (f+96) (by omega) (by omega)
  have a4 := k1 (f+128) (by omega) (by omega)
  have a5 := k1 (f+160) (by omega) (by omega)
  have a6 := k1 (f+192) (by omega) (by omega)
  unfold mword at a0 a1 a2 a3 a4 a5 a6
  mem_simp at a0 a1 a2 a3 a4 a5 a6
  have fp1 := r1.free
  have wf1 := r1.wf
  simp only [Nat.add_assoc, Nat.reduceAdd] at fp1 r1
  subst hd
  have k1' : ∀ i, 128 ≤ i → i + 32 ≤ f + 224 → (m1.read i 32).1.toB256 = _ :=
    fun i lo hi => k1 i lo hi
  clear e
  ow at p
  mnorm [fp1, a0, a1, a2, a3, a4, a5, a6, Nat.add_comm 64 (f+96), Nat.add_comm 32 (f+96),
    Nat.add_comm 96 (f+96), List.set] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 195) (by decide) rfl p
  have q := e.cut
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  cases eq
  clear e
  ow at p
  okec at p
  ow at p
  mnorm [fp1, a0, a1, a2, a3, a4, a5, a6, Nat.add_comm 64 (f+800), Nat.add_comm 64 (f+96),
    Nat.add_comm 32 (f+96), Nat.add_comm 96 (f+96), List.set] at p
  enclen (f+992) 384 at p
  simp only [Nat.add_comm 32 (f+992), Nat.add_assoc, Nat.reduceAdd] at p
  simp (disch := mem_disch) only [read_352, read320, read_288, read_extend, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc, genesisHead_fold] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,?_,?_,?_,p⟩
  · mem_simp
  · intro i lo hi
    have := k1' i lo (by omega)
    unfold mword at this ⊢
    mem_simp
    rw [this]
    mem_simp
  all_goals unfold mword
  all_goals mem_simp
  · rw [a5]
    rfl

end Blanc.Lift.FlatSafeOwner
