import Flat.Store.Layout

namespace Flat.Store
variable {h : Hash} {s : Table} {b : Local.Book} {r : Local.Request}
  {w : Rules} {o chain g : Nat} {p : Local.Packet}

/-- Only two history comparisons are involved in an edit. No global
injectivity assumption on a 256-bit hash of arbitrary histories. -/
def Distinct (h : Hash) (x y : Local.Group) :=
  compress h x = compress h y → x = y

structure NoCollision (h : Hash) (b : Local.Book) (r : Local.Request) : Prop where
  issuer : ∀ a x, Local.issuer b r = some (a, x) → Distinct h x r.registration
  target : ∀ x i k, r.op = .set x i k → Distinct h (b r.target) x

theorem matching (rep : Represents h b s)
    (ht : ∀ x i k, r.op = .set x i k → Distinct h (b r.target) x) :
    expected s (encode h r) = Local.expectedState (b r.target) r.op := by
  cases hr : r.op with
  | retire n => simp [expected, encode, encodeOp, hr, Local.expectedState, rep.header]
  | set x i k =>
    have iff : compress h (b r.target) = compress h x ↔ b r.target = x :=
      ⟨ht x i k hr, congrArg (compress h)⟩
    simp [expected, encode, encodeOp, hr, Local.expectedState, rep.header, iff]

theorem same_permission (rep : Represents h b s)
    (he : Local.expectedState (b r.target) r.op = true) (k : Credential) :
    permission s k (encode h r) = Local.permission k r := by
  cases hr : r.op with
  | retire n => simp [permission, encode, encodeOp, hr, Local.permission]
  | set x i after =>
    simp [Local.expectedState, hr] at he
    cases hx : x.get i <;>
      simp [permission, encode, encodeOp, hr, Local.permission, rep.lookup, row, he, hx]

theorem same_format (rep : Represents h b s)
    (he : Local.expectedState (b p.req.target) p.req.op = true) :
    wellFormed w o s (pack h p) = Local.wellFormed (interpret h w) o p := by
  cases hr : p.req.op with
  | retire n => simp [wellFormed, pack, encode, encodeOp, hr, Local.wellFormed]
  | set x i after =>
    simp [Local.expectedState, hr] at he
    cases after <;>
      simp [wellFormed, pack, encode, encodeOp, hr, Local.wellFormed, interpret, rep.lookup, row, he]
    rename_i k
    cases k.key <;> rfl

theorem same_verdict (rep : Represents h b s) (nc : NoCollision h b p.req) :
    ok w o s (pack h p) = Local.ok (interpret h w) o b p := by
  have look : read s (encode h p.req).source (encode h p.req).actor =
      (Local.issuer b p.req).map (fun (a, x) => (a, compress h x)) := rep.lookup _ _
  unfold ok Local.ok
  simp only [pack, look, matching rep nc.target]
  cases hi : Local.issuer b p.req with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a, x⟩
    have iff : compress h x = (encode h p.req).registration ↔ x = p.req.registration :=
      ⟨nc.issuer a x hi, congrArg (compress h)⟩
    cases he : Local.expectedState (b p.req.target) p.req.op with
    | false => simp
    | true =>
      have hf := same_format (w := w) (o := o) (p := p) rep he
      unfold pack at hf
      rw [hf]
      simp [iff, same_permission rep he, interpret]

theorem noCollision_of_valid {u : Local.Book} (h : Hash)
    (ok : Local.applyPacket (interpret h w) o b p = some u) : NoCollision h b p.req := by
  obtain ⟨k, hi, _, _⟩ := Local.authorized ok
  constructor
  · intro a x hx _
    rw [hi] at hx
    exact (congrArg Prod.snd (Option.some.inj hx)).symm
  · intro _ _ _ hop _
    exact Local.exact_prior ok hop

/-- Valid requests are never lost through compaction, even for an arbitrary hash. -/
theorem forward {u : Local.Book} (rep : Represents h b s)
    (ha : Local.applyPacket (interpret h w) o b p = some u) :
    ∃ t, applyPacket h w o s (pack h p) = some t ∧ Represents h u t := by
  obtain ⟨he, hu⟩ := Local.applied ha
  obtain ⟨_, _, hc, _⟩ := Local.authorized ha
  refine ⟨write h s (encode h p.req), ?_, hu.symm ▸ preserved rep hc⟩
  unfold applyPacket
  rw [same_verdict rep (noCollision_of_valid h ha), he]
  rfl

theorem same_approval {stamp : Local.Group} {q : Query} (rep : Represents h b s)
    (nc : ∀ a x, (b g).get q.id = some (a, x) → Distinct h x stamp) :
    accepts w o chain s g (compress h stamp) q =
      Local.accepts (interpret h w) o chain b g stamp q := by
  cases hr : (b g).get q.id with
  | none => simp [accepts, Local.accepts, rep.lookup, row, hr]
  | some pair =>
    rcases pair with ⟨a, x⟩
    have iff : compress h x = compress h stamp ↔ x = stamp :=
      ⟨nc a x hr, congrArg (compress h)⟩
    simp [accepts, Local.accepts, rep.lookup, rep.header, row, hr, iff, interpret]

end Flat.Store
