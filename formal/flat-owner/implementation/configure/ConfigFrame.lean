import FlatV.ConfigSwitch
import OwnerEvm.WordEncoding

/-! A configuration changes the scheme catalog while keeping the observed rows
and groups intact. Only the slots read by this query need separation. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {r : Agile.Row} {v : Scheme}
  {g : Local.Group}

/-- Retirement writes the target's status word. Enabling writes it and the
target's profile words (none for a built-in ID). -/
def Untouched (s : Sevm) (j : Nat) : Prop :=
  if cdw s 228 = 0 then j % 2^256 ≠ mapSlot (targetId s) 5 % 2^256
  else Outside (targetId s) j

structure Frame (s : Sevm) (b : Devm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  era : Untouched s 0
  plan : Untouched s 1
  row : ∀ i, i < 5 → Untouched s (mapSlot (rowId r) 3 + i)
  head : ∀ i, i < 2 → Untouched s (headSlot (eraOf (words s b)) r.group + i)
  status : Agile.ident v ≠ targetId s → Untouched s (c.slot (Agile.ident v) 5)
  profileFlag : Agile.ident v ≠ targetId s → Untouched s (c.slot (Agile.ident v) 4 + 5)
  named : Agile.ident v = targetId s → v = target s

/-- Built-in profiles are not stored: the target's kind after enabling a built-in
ID is the built-in profile's. The submitted profile hashes to that ID, so it is
the built-in profile unless their two 224-byte encodings collide under Keccak-256
(`builtin_collision`). This is a hash assumption. -/
def BuiltinNamed (s : Sevm) : Prop :=
  builtinCode (targetId s) ≠ 0 → proposed s = builtinProfile (builtinCode (targetId s))

/-- The seven words `Profiles.id` hashes: the format tag and the six profile fields. -/
def profileWords (p : Profile) : List Nat :=
  [profileFormat, p.adapter, p.runtime, p.dependency, p.dependencyRuntime, p.parameters,
    if p.oneTime then 1 else 0]

/-- The 224 bytes `Profiles.id` hashes. -/
def profileBytes (p : Profile) : Bytes := toU8 (OwnerEvm.words (profileWords p))

theorem profileHash_bytes (p : Profile) : profileHash p = (Bytes.keccak (profileBytes p)).toNat := by
  simp only [profileHash, profileBytes, profileWords, OwnerEvm.words, List.append_nil, List.append_assoc, Hk]

private theorem words_bytes (xs : List Nat) : ∀ x ∈ OwnerEvm.words xs, x < 256 := by
  induction xs with
  | nil => intro x h; cases h
  | cons y ys ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact be_lt 32 y x h
    · exact ih x h

private theorem toU8_inj {xs ys : List Nat} (hx : ∀ x ∈ xs, x < 256) (hy : ∀ y ∈ ys, y < 256)
    (h : toU8 xs = toU8 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases h
  | cons x xs ih => cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [toU8, List.map_cons, List.cons.injEq] at h
      obtain ⟨hd,tl⟩ := h
      have ex := hx x (List.mem_cons_self ..)
      have ey := hy y (List.mem_cons_self ..)
      have e : x = y := by
        have := congrArg UInt8.toNat hd
        simp only [UInt8.toNat_ofNat', Nat.reducePow] at this
        omega
      rw [e, ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun a ha => hy a (List.mem_cons_of_mem _ ha)) tl]

private theorem profileWords_inj {p q : Profile} (h : profileWords p = profileWords q) : p = q := by
  obtain ⟨a,r,d,dr,pa,o⟩ := p
  obtain ⟨a',r',d',dr',pa',o'⟩ := q
  simp only [profileWords, List.cons.injEq] at h
  obtain ⟨_,ha,hr,hd,hdr,hpa,ho,_⟩ := h
  subst ha hr hd hdr hpa
  have : o = o' := by cases o <;> cases o' <;> simp_all
  subst this
  rfl

private theorem flag_lt (o : Bool) : (if o = true then (1:Nat) else 0) < 2^256 := by
  cases o <;> decide

private theorem proposed_fits (s : Sevm) : ∀ x ∈ profileWords (proposed s), x < 2^256 := by
  simp only [profileWords, proposed, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact Hk_lt _
  all_goals first | exact cdw_lt .. | exact flag_lt _

private theorem builtin_fits (c : Nat) : ∀ x ∈ profileWords (builtinProfile c), x < 2^256 := by
  unfold builtinProfile
  split_ifs <;>
  · simp only [profileWords, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact Hk_lt _ | norm_num

/-- A configure call that violates `BuiltinNamed` exhibits a Keccak-256 collision on full
inputs: the submitted profile and the built-in profile its ID names have different 224-byte
encodings with the same hash. -/
theorem builtin_collision (h : ¬ BuiltinNamed s) :
    profileBytes (proposed s) ≠ profileBytes (builtinProfile (builtinCode (targetId s))) ∧
      Bytes.keccak (profileBytes (proposed s)) =
        Bytes.keccak (profileBytes (builtinProfile (builtinCode (targetId s)))) := by
  unfold BuiltinNamed at h
  rw [Classical.not_imp] at h
  obtain ⟨bc,ne⟩ := h
  refine ⟨fun eq => ne (profileWords_inj (words_inj _ _ (proposed_fits s) (builtin_fits _)
    (toU8_inj (words_bytes _) (words_bytes _) eq))), ?_⟩
  apply B256.toNat_inj
  rw [← profileHash_bytes, ← profileHash_bytes, builtin_hash _ bc]
  rfl


theorem Effect.other (effect : Effect s b d) (j : Nat) (away : Untouched s j) :
    words s d j = words s b j := by
  unfold Effect at effect
  unfold Untouched at away
  unfold words
  split_ifs at effect away
  · rw [effect,wrRetire,ite_eq_right away]
  · rw [effect.write]
    exact enable_other j away

private theorem target_flags (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s)) :
    statusRetired.read (statusWords c (words s d) (targetId s)) =
      (if switch s = .retire then 1 else statusRetired.read (statusWords c (words s b) (targetId s))) ∧
    statusAdmitted.read (statusWords c (words s d) (targetId s)) =
      (if switch s = .enable then eraOf (words s b)
        else statusAdmitted.read (statusWords c (words s b) (targetId s))) := by
  obtain ⟨rd,ad⟩ := status_reads (s := s) hash d (targetId s)
  obtain ⟨rb,ab⟩ := status_reads (s := s) hash b (targetId s)
  rw [rd,ad,rb,ab]
  by_cases off : cdw s 228 = 0
  · have sw : switch s = .retire := by rw [switch, ite_eq_left off]
    rw [Effect, ite_eq_left off] at effect
    have word : sto d s.currentTarget (mapSlot (targetId s) 5) =
        put 64 8 (sto b s.currentTarget (mapSlot (targetId s) 5)) 1 := by
      rw [effect,wrRetire,ite_eq_left rfl]
    rw [sw, word]
    simp only [↓reduceIte, reduceCtorEq]
    exact put_retired _
  · have sw : switch s = .enable := by rw [switch, ite_eq_right off]
    rw [Effect, ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency effect.write (sep off)
    rw [sw]
    simp only [↓reduceIte, reduceCtorEq]
    rw [enabled.retired,enabled.admitted,eraOf_words]
    exact ⟨rfl,rfl⟩

theorem preserve (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s)) (named : BuiltinNamed s)
    (frame : Frame s b c r v) (pre : RepAt c (words s b) m r v) :
    RepAt c (words s d) (next s m g) r v := by
  have keep : ∀ j, Untouched s j → words s d j = words s b j := effect.other
  have z := keep 0 frame.era
  have eraEq : era.read (words s d) = era.read (words s b) := by simp only [Field.read, era, z]
  have eras : eraOf (words s d) = eraOf (words s b) := by unfold eraOf; rw [eraEq]
  have plan : planOf c (words s d) = planOf c (words s b) := by
    unfold planOf
    rw [eraEq, show planHash.read (words s d) = planHash.read (words s b) by
      simp only [Field.read, planHash, keep 1 frame.plan]]
  have same : ∀ i, i < 2 → groupWords c (words s d) r.group i = groupWords c (words s b) r.group i := by
    intro i hi
    have h := keep _ (frame.head i hi)
    simp only [headSlot] at h
    simp only [groupWords,eras,hash,groups,atOffset]
    exact h
  have hd : headDigest.read (groupWords c (words s d) r.group) =
      headDigest.read (groupWords c (words s b) r.group) := by
    simp only [headDigest,Field.read,same 0 (by decide)]
  have he : headEpoch.read (groupWords c (words s d) r.group) =
      headEpoch.read (groupWords c (words s b) r.group) := by
    simp only [headEpoch,Field.read,same 1 (by decide)]
  have hw : headWrites.read (groupWords c (words s d) r.group) =
      headWrites.read (groupWords c (words s b) r.group) := by
    simp only [headWrites,Field.read,same 1 (by decide)]
  have hc : created.read (words s d) = created.read (words s b) := by
    simp only [created,Field.read,z]
  have hat : headAt c (words s d) r.group = headAt c (words s b) r.group := by
    unfold headAt
    dsimp only
    rw [hd, he, hw, hc, eras]
  have rows5 : ∀ i, i < 5 → rowWords c (words s d) r i = rowWords c (words s b) r i := by
    intro i hi
    simp only [rowWords,hash,rows,atOffset]
    exact keep _ (frame.row i hi)
  have cred : live c (words s d) r = live c (words s b) r := live_congr _ _ z rows5 he
  have catalog : phase c (words s d) (Agile.ident v) = (next s m g).catalog v := by
    have flags := target_flags hash auth effect sep
    refine configure_catalog pre (fun h => frame.named (h.trans (ident_target s))) eraEq ?_ ?_ ?_
    · intro h
      have h' : Agile.ident v = targetId s := h.trans (ident_target s)
      rw [h', (status_reads (s := s) hash b _).1]
      exact auth.unretired
    · by_cases h : Agile.ident v = targetId s
      · rw [h, flags.1]
        simp only [order, ident_target, true_and]
      · have u := keep _ (frame.status h)
        have cond : ¬ (Agile.ident v = Agile.ident (order s m g).target ∧ (order s m g).action = .retire) := by
          simp only [order, ident_target, h, false_and, not_false_eq_true]
        rw [ite_eq_right cond]
        simp only [statusRetired, statusWords, Field.read, status, atSlot, Nat.add_zero, words_mod,
          show words s d (c.slot (Agile.ident v) 5) = words s b (c.slot (Agile.ident v) 5) from u]
    · by_cases h : Agile.ident v = targetId s
      · rw [h, flags.2]
        simp only [order, ident_target, true_and]
      · have u := keep _ (frame.status h)
        have cond : ¬ (Agile.ident v = Agile.ident (order s m g).target ∧ (order s m g).action = .enable) := by
          simp only [order, ident_target, h, false_and, not_false_eq_true]
        rw [ite_eq_right cond]
        simp only [statusAdmitted, statusWords, Field.read, status, atSlot, Nat.add_zero, words_mod,
          show words s d (c.slot (Agile.ident v) 5) = words s b (c.slot (Agile.ident v) 5) from u]
  refine ⟨eras.trans pre.generation,plan.trans pre.plan,he.trans pre.groupEpoch,?_,?_,?_,catalog,?_⟩
  · rw [hat]; exact pre.writes
  · rw [hat]; exact pre.digest
  · rw [cred]; exact pre.credential
  intro on
  by_cases tv : v = target s
  · subst tv
    have sw : switch s = .enable := by
      have h : (next s m g).catalog (target s) = Agile.switchPhase (switch s) := by
        simp only [next, Agile.toggle, order, ↓reduceIte]
      rw [h] at on
      cases hs : switch s
      · rfl
      · rw [hs] at on; exact absurd on (by decide)
    have off : cdw s 228 ≠ 0 := by
      intro z0
      rw [switch, ite_eq_left z0] at sw
      exact absurd sw (by decide)
    rw [Effect,ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency effect.write (sep off)
    rw [ident_target]
    unfold words
    rw [← profileWord_eq hash, enabled.profile, kind_target]
    split
    · rfl
    · rename_i bc
      rw [← named bc]
  · have ne : Agile.ident v ≠ targetId s := fun h => tv (frame.named h)
    have old : (next s m g).catalog v = m.catalog v := by
      simp only [next, Agile.toggle, order, tv, ↓reduceIte]
    rw [old] at on
    rw [← pre.kindOf on]
    unfold profileOf
    split
    · rfl
    · unfold tableProfile
      dsimp only
      rw [show oneTime.read (atSlot (words s d) (c.slot (Agile.ident v) profiles.slot)) =
          oneTime.read (atSlot (words s b) (c.slot (Agile.ident v) profiles.slot)) by
        simp only [Field.read, oneTime, profiles, atOffset]
        rw [keep _ (frame.profileFlag ne)]]

theorem preserve_rep {reads : Agile.Row → Scheme → Prop} (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s)) (named : BuiltinNamed s)
    (frames : ∀ r v, reads r v → Frame s b c r v) (pre : Rep c reads (words s b) m) :
    Rep c reads (words s d) (next s m g) :=
  fun r v h => preserve hash auth effect sep named (frames r v h) (pre r v h)

end Blanc.Lift.FlatSafeOwner.Config
