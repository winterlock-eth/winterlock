import Flat.Store.Refinement

namespace Flat.Store
variable {h : Hash} {s t : Table} {b : Local.Book} {w : Rules} {o : Nat} {p : Packet}

def expandOp (current : Local.Group) : Op → Local.Op
  | .set _ i k => .set current i k
  | .retire n => .retire n

def expand (b : Local.Book) (p : Packet) (x : Local.Group) : Local.Packet :=
  ⟨⟨p.req.source, p.req.actor, x, p.req.target, expandOp (b p.req.target) p.req.op⟩,
   p.sig, p.accept⟩

theorem reconstruction (rep : Represents h b s)
    (yes : ok w o s p = true) :
    ∃ q, pack h q = p ∧ NoCollision h b q.req := by
  unfold ok at yes
  rw [rep.lookup] at yes
  unfold row at yes
  cases hi : (b p.req.source).get p.req.actor with
  | none => simp [hi] at yes
  | some pair =>
    rcases pair with ⟨a,x⟩
    simp [hi] at yes
    obtain ⟨⟨⟨⟨hx, he⟩, _⟩, _⟩, _⟩ := yes
    refine ⟨expand b p x, ?_, ?_⟩
    · rcases p with ⟨⟨source,actor,stamp,target,op⟩,sig,accept⟩
      cases op <;> simp [expected, rep.header] at he <;>
        simp [pack, expand, expandOp, encode, encodeOp, hx, he]
    · constructor
      · intro _ _ heq _
        change (b p.req.source).get p.req.actor = _ at heq
        rw [hi] at heq
        exact (congrArg Prod.snd (Option.some.inj heq)).symm
      · intro y i k hop _
        simp only [expand] at hop ⊢
        cases hh : p.req.op <;> simp [hh, expandOp] at hop
        exact hop.1

/-- All accepted compact inputs have an exact execution from the represented
state. The oracle checks compact statements. Intent about an exact history
additionally requires the comparison assumptions of same_verdict. -/
theorem sound (rep : Represents h b s) (ha : applyPacket h w o s p = some t) :
    ∃ q u, pack h q = p ∧ Local.applyPacket (interpret h w) o b q = some u ∧
      Represents h u t := by
  have yes : ok w o s p = true := by
    unfold applyPacket at ha
    split at ha <;> simp_all
  obtain ⟨q, rfl, nc⟩ := reconstruction rep yes
  rw [same_verdict rep nc] at yes
  have hv : Local.applyPacket (interpret h w) o b q = some (Local.commit b q.req) := by
    simp [Local.applyPacket, yes]
  obtain ⟨_, ht, hr⟩ := forward rep hv
  rw [ha] at ht
  exact ⟨q, _, rfl, hv, (Option.some.inj ht).symm ▸ hr⟩

theorem refused {q : Local.Packet} (rep : Represents h b s) (nc : NoCollision h b q.req) :
    applyPacket h w o s (pack h q) = none ↔
      Local.applyPacket (interpret h w) o b q = none := by
  simp [applyPacket, Local.applyPacket, same_verdict rep nc]

inductive Run (h : Hash) (w : Rules) (o : Nat) : Table → Table → Prop where
  | refl (s : Table) : Run h w o s s
  | next {s t u : Table} (p : Packet) :
      Run h w o s t → applyPacket h w o t p = some u → Run h w o s u

theorem forward_run {u : Local.Book} (rep : Represents h b s)
    (run : Local.Run (interpret h w) o b u) :
    ∃ t, Run h w o s t ∧ Represents h u t := by
  induction run with
  | refl => exact ⟨_, .refl _, rep⟩
  | next p _ ok ih =>
    obtain ⟨_,r,rel⟩ := ih
    obtain ⟨_,step,after⟩ := forward rel ok
    exact ⟨_, .next (pack h p) r step, after⟩

theorem sound_run (rep : Represents h b s) (run : Run h w o s t) :
    ∃ u, Local.Run (interpret h w) o b u ∧ Represents h u t := by
  induction run with
  | refl => exact ⟨_, .refl _, rep⟩
  | next p _ ok ih =>
    obtain ⟨_,r,rel⟩ := ih
    obtain ⟨q,_,_,step,after⟩ := sound rel ok
    exact ⟨_, .next q r step, after⟩

end Flat.Store
