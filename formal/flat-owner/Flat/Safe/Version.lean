/-! The Safe version gate on the legacy signature entry (D17, contract
05870c16). `isValidSignature(bytes,bytes)` asks its caller's `VERSION()` and
refuses an answer that is not one short ABI string, or one that starts with
0., 1.0., 1.1., 1.2. or 1.3. Safe 1.3.0 reaches this entry from its message
handler with a message's raw bytes and never checks that they hash to the
digest, so a 66-byte transaction preimage would pass there as a message.
The `bytes32` entry (Safe 1.5.0 supplies the hash) has no gate.

The answer is modelled at the word level the assembly reads: the call's
success, the return size and the three words copied back. The data word of
a string is its bytes, zero-padded, as a big-endian number. Any caller can
claim a version: the gate excludes Safes that report an old one, nothing more. -/
namespace Flat.Safe.Version

/-- What `_safeFrom14` reads after `staticcall(gas(), caller(), p, 4, p, 96)`. -/
structure Answer where
  ok : Bool
  size : Nat
  offset : Nat
  length : Nat
  data : Nat
deriving DecidableEq

/-- Big-endian number of a byte string. -/
def word (bytes : List Nat) : Nat := bytes.foldl (fun acc b => acc * 256 + b) 0

/-- `lead := shr(224, mload(add(p, 64)))`, then the five comparisons. -/
def old (lead : Nat) : Bool :=
  lead / 2 ^ 16 == 0x302e || lead == 0x312e302e || lead == 0x312e312e ||
    lead == 0x312e322e || lead == 0x312e332e

/-- `FlatSafeOwner._safeFrom14`. -/
def from14 (a : Answer) : Bool :=
  a.ok && a.size == 96 && a.offset == 32 && decide (a.length < 33) && !old (a.data / 2 ^ 224)

/-- A caller that answers with the short string `s`, ABI-encoded. -/
def answer (s : List Nat) : Answer :=
  ⟨true, 96, 32, s.length, word (s ++ List.replicate (32 - s.length) 0)⟩

/-- The legacy entry: a 66-byte preimage, the gate, then the ordinary validation
of its hash. -/
def legacy (a : Answer) (data : List Nat) (validate : List Nat → Bool) : Bool :=
  data.length == 66 && from14 a && validate data

/-- The prefixes of versions before 1.4, in ASCII: 0., 1.0., 1.1., 1.2., 1.3. -/
def oldPrefixes : List (List Nat) :=
  [[0x30, 0x2e], [0x31, 0x2e, 0x30, 0x2e], [0x31, 0x2e, 0x31, 0x2e], [0x31, 0x2e, 0x32, 0x2e],
    [0x31, 0x2e, 0x33, 0x2e]]

/-- An x.y.z version string in ASCII. -/
def version (x y z : Nat) : List Nat := [0x30 + x, 0x2e, 0x30 + y, 0x2e, 0x30 + z]

theorem word_append (xs ys : List Nat) : word (xs ++ ys) = word xs * 256 ^ ys.length + word ys := by
  have shift : ∀ (zs : List Nat) (acc : Nat),
      zs.foldl (fun acc b => acc * 256 + b) acc = acc * 256 ^ zs.length + word zs := by
    intro zs
    induction zs with
    | nil => intro acc; simp [word]
    | cons z rest ih =>
      intro acc
      simp only [List.foldl_cons, word]
      rw [ih, ih (0 * 256 + z), List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add,
        Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ rest.length), Nat.add_assoc]
  unfold word
  rw [List.foldl_append, shift]
  rfl

theorem word_lt {bytes : List Nat} (small : ∀ b ∈ bytes, b < 256) : word bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [word]
  | cons b rest ih =>
    have hb := small b (by simp)
    have hr := ih (fun x hx => small x (by simp [hx]))
    have split : word (b :: rest) = b * 256 ^ rest.length + word rest := by
      have := word_append [b] rest
      simpa [word] using this
    rw [split, List.length_cons, Nat.pow_succ]
    have : (b + 1) * 256 ^ rest.length ≤ 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (256 ^ rest.length) 256]
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- The leading bytes of a 32-byte word, read by a right shift. -/
theorem lead_of {pfx rest : List Nat} (small : ∀ b ∈ rest, b < 256) :
    word (pfx ++ rest) / 256 ^ rest.length = word pfx := by
  rw [word_append, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 256)),
    Nat.div_eq_of_lt (word_lt small), Nat.zero_add]

theorem old_refused {a : Answer} (h : old (a.data / 2 ^ 224) = true) : from14 a = false := by
  simp [from14, h]

/-- Every answer that starts with an old prefix is refused. -/
theorem refuses_old {pfx s : List Nat} (hp : pfx ∈ oldPrefixes) (starts : pfx <+: s)
    (small : ∀ b ∈ s, b < 256) (short : s.length ≤ 32) : from14 (answer s) = false := by
  obtain ⟨rest, rfl⟩ := starts
  apply old_refused
  show old (word (pfx ++ rest ++ List.replicate (32 - (pfx ++ rest).length) 0) / 2 ^ 224) = true
  rw [List.append_assoc]
  have smallRest : ∀ b ∈ rest ++ List.replicate (32 - (pfx ++ rest).length) 0, b < 256 := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact small b (List.mem_append_right _ h)
    · rw [List.eq_of_mem_replicate h]; decide
  have len : (rest ++ List.replicate (32 - (pfx ++ rest).length) 0).length = 32 - pfx.length := by
    simp only [List.length_append, List.length_replicate] at short ⊢
    omega
  have lead := lead_of (pfx := pfx) smallRest
  rw [len] at lead
  generalize word (pfx ++ (rest ++ List.replicate (32 - (pfx ++ rest).length) 0)) = D at lead ⊢
  simp only [oldPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold old
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · have h : D / 2 ^ 224 / 2 ^ 16 = 0x302e := by
      rw [Nat.div_div_eq_div_mul]
      exact lead
    rw [h]; rfl
  all_goals
    have h : D / 2 ^ 224 = word _ := lead
    rw [h]
    decide

/-- Concrete Safe versions: 1.4.1 and 1.5.0 pass, 1.0.0 to 1.3.0 do not. -/
theorem versions :
    from14 (answer (version 1 4 1)) = true ∧ from14 (answer (version 1 5 0)) = true ∧
    from14 (answer (version 1 4 0)) = true ∧
    from14 (answer (version 1 3 0)) = false ∧ from14 (answer (version 1 2 0)) = false ∧
    from14 (answer (version 1 1 1)) = false ∧ from14 (answer (version 1 0 0)) = false ∧
    from14 (answer (version 0 1 0)) = false := by decide

theorem word_cons (x : Nat) (xs : List Nat) : word (x :: xs) = x * 256 ^ xs.length + word xs := by
  have := word_append [x] xs
  simpa [word] using this

theorem word_inj {xs ys : List Nat} (len : xs.length = ys.length) (sx : ∀ b ∈ xs, b < 256)
    (sy : ∀ b ∈ ys, b < 256) (eq : word xs = word ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at len
  | cons x xr ih =>
    cases ys with
    | nil => simp at len
    | cons y yr =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [word_cons, word_cons, len] at eq
      have hx := word_lt (fun b hb => sx b (List.mem_cons_of_mem _ hb))
      have hy := word_lt (fun b hb => sy b (List.mem_cons_of_mem _ hb))
      rw [len] at hx
      have pos : 0 < 256 ^ yr.length := Nat.pow_pos (by decide)
      have e1 : x = y := by
        have h : (x * 256 ^ yr.length + word xr) / 256 ^ yr.length =
            (y * 256 ^ yr.length + word yr) / 256 ^ yr.length := by rw [eq]
        rwa [Nat.add_comm (x * _), Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add,
          Nat.add_comm (y * _), Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hy,
          Nat.zero_add] at h
      subst e1
      rw [ih len (fun b hb => sx b (List.mem_cons_of_mem _ hb))
        (fun b hb => sy b (List.mem_cons_of_mem _ hb)) (Nat.add_left_cancel eq)]

/-- Padding cannot fake a prefix without zero bytes. -/
theorem starts_of_padded : ∀ (q s : List Nat) (k : Nat), q.length ≤ s.length + k →
    (s ++ List.replicate k 0).take q.length = q → (∀ b ∈ q, b ≠ 0) → q <+: s
  | [], _, _, _, _, _ => List.nil_prefix
  | b :: qr, [], k, room, h, nz => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at room; omega⟩
    simp [List.replicate_succ] at h
    exact absurd h.1.symm (nz b (by simp))
  | b :: qr, x :: sr, k, room, h, nz => by
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.cons.injEq] at h room
    obtain ⟨rfl, rest⟩ := h
    exact List.cons_prefix_cons.mpr ⟨rfl, starts_of_padded qr sr k (by omega) rest
      (fun c hc => nz c (List.mem_cons_of_mem _ hc))⟩

theorem prefix_of_word {s q : List Nat} (small : ∀ b ∈ s, b < 256) (short : s.length ≤ 32)
    (hq : q.length ≤ 4) (qs : ∀ b ∈ q, b < 256) (nz : ∀ b ∈ q, b ≠ 0)
    (eq : word ((s ++ List.replicate (32 - s.length) 0).take q.length) = word q) : q <+: s := by
  apply starts_of_padded q s (32 - s.length) (by omega) _ nz
  apply word_inj _ _ qs eq
  · simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  · intro b hb
    rcases List.mem_append.mp (List.mem_of_mem_take hb) with h | h
    · exact small b h
    · rw [List.eq_of_mem_replicate h]; decide

/-- The converse of `refuses_old`: a short string that starts with none of
the old prefixes passes. With it, the gate on a well-formed answer is
exactly "does not start with 0., 1.0., 1.1., 1.2. or 1.3.". -/
theorem accepts_new {s : List Nat} (small : ∀ b ∈ s, b < 256) (short : s.length ≤ 32)
    (fresh : ∀ pfx ∈ oldPrefixes, ¬ pfx <+: s) : from14 (answer s) = true := by
  let T := s ++ List.replicate (32 - s.length) 0
  have hT : T.length = 32 := by simp [T]; omega
  have smallT : ∀ b ∈ T, b < 256 := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact small b h
    · rw [List.eq_of_mem_replicate h]; decide
  have lead4 : word T / 2 ^ 224 = word (T.take 4) := by
    have h := lead_of (pfx := T.take 4) (rest := T.drop 4)
      (fun b hb => smallT b (List.mem_of_mem_drop hb))
    rw [List.take_append_drop, List.length_drop, hT] at h
    exact h
  have lead2 : word (T.take 4) / 2 ^ 16 = word (T.take 2) := by
    have h := lead_of (pfx := (T.take 4).take 2) (rest := (T.take 4).drop 2)
      (fun b hb => smallT b (List.mem_of_mem_take (List.mem_of_mem_drop hb)))
    rw [List.take_append_drop, List.length_drop, List.length_take, hT, List.take_take] at h
    exact h
  have notOld : old (word T / 2 ^ 224) = false := by
    rw [lead4]
    cases h : old (word (T.take 4)) with
    | false => rfl
    | true =>
      exfalso
      unfold old at h
      rw [lead2] at h
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at h
      have mem : ∀ q ∈ oldPrefixes, word (T.take q.length) = word q → False := fun q hq eq =>
        fresh q hq (prefix_of_word small short
          (by simp [oldPrefixes] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp [oldPrefixes] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
          (by simp [oldPrefixes] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) eq)
      rcases h with h | h | h | h | h
      · exact mem [0x30, 0x2e] (by simp [oldPrefixes]) h
      · exact mem [0x31, 0x2e, 0x30, 0x2e] (by simp [oldPrefixes]) h
      · exact mem [0x31, 0x2e, 0x31, 0x2e] (by simp [oldPrefixes]) h
      · exact mem [0x31, 0x2e, 0x32, 0x2e] (by simp [oldPrefixes]) h
      · exact mem [0x31, 0x2e, 0x33, 0x2e] (by simp [oldPrefixes]) h
  show (true && 96 == 96 && 32 == 32 && decide (s.length < 33) && !old (word T / 2 ^ 224)) = true
  rw [notOld]
  have fits : s.length < 33 := by omega
  simp [fits]

/-- No answer, a failed call or a malformed encoding is refused. -/
theorem malformed (a : Answer) (bad : a.ok = false ∨ a.size ≠ 96 ∨ a.offset ≠ 32 ∨ 33 ≤ a.length) :
    from14 a = false := by
  unfold from14
  rcases bad with h | h | h | h <;> simp [h] <;> omega

/-- The legacy entry validates only for a caller that passes the gate. -/
theorem legacy_gate {a : Answer} {data : List Nat} {validate : List Nat → Bool}
    (yes : legacy a data validate = true) :
    data.length = 66 ∧ from14 a = true ∧ validate data = true := by
  simp only [legacy, Bool.and_eq_true, beq_iff_eq] at yes
  exact ⟨yes.1.1, yes.1.2, yes.2⟩

/-- A Safe before 1.4 gets no approval from the legacy entry, whatever the
data and the envelope. -/
theorem pre14_refused {pfx s data : List Nat} {validate : List Nat → Bool}
    (hp : pfx ∈ oldPrefixes) (starts : pfx <+: s) (small : ∀ b ∈ s, b < 256)
    (short : s.length ≤ 32) : legacy (answer s) data validate = false := by
  simp [legacy, refuses_old hp starts small short]

end Flat.Safe.Version
