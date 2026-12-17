import FlatV.LiveHead
import FlatV.LiveRowAt
import FlatV.LiveDigest
import FlatV.EditDigestHead
import FlatV.LiveHeadAll

/-! `head(group)` (entry 89) for every group, as the actions call it (the free pointer
inside memory), and the `*_known` forms, which add the returned head's three words from
the backward lemmas (`headRun`, `headPubRun`) applied to the constructed run. The walks
themselves are progress/LiveHeadAll's `headEvery_fwd` and `headPubEvery_fwd`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return of a head pointer `hp` whose three words are `h`, in the state's
storage `B`: memory grown below `L`, the free pointer `fe` at most `f + K`, the
words from 128 below `f` kept, at most `c` spent out of the potential. -/
abbrev RetHead (L c : Nat) (M : Mem) (S : List B256) (G f K : Nat) (B : Devm) (h : HeadWords) (o : Outcome) :
    Prop :=
  ∃ b' hp m g fe, o = .returned (St b' (Nat.toB256 hp :: S) m g) ∧ b'.state = B.state ∧ After L M m ∧
    HeadIn m f fe hp h ∧ mword m 64 = Nat.toB256 fe ∧ f ≤ fe ∧ fe ≤ f + K ∧ Keeps M m f ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetHead.ret {L c f K : Nat} {M : Mem} {S : List B256} {G : Nat} {B : Devm} {h : HeadWords}
    (o : Outcome) (r : RetHead L c M S G f K B h o) : ∃ D, o = .returned D :=
  let ⟨_, _, _, _, _, e, _⟩ := r; ⟨_, e⟩

/-- `_head(e, group)` with the returned head's words: `headWords` of the state
`b` (the genesis head in era 1's untouched group 0, the stored head otherwise). -/
theorem headAll_known {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (he : eN < 2^64) (hg : gN < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2336 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 20000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: Nat.toB256 eN :: tag :: S) M G) t_21b3_c172
      (RetHead L 20000 M S G f 4288 b (headWords (sto b s.currentTarget) (genesisMaterial s b) eN gN)) := by
  obtain ⟨o, p, run⟩ := headEvery_fwd (eN := eN) (gN := gN) (tag := tag) fork gh hLb wf fp al hL hM hf lo
    (by omega) room gas
  obtain ⟨b', x, m, g, rfl, af, hgas⟩ := p
  obtain ⟨a, m', g', hp, fe, sa, eq, hin, rm, l, u, k⟩ :=
    headRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ he hg (SFunc.RunExact.toRun run)
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hm := St.memory_inj eq
  have hs := St.state_inj eq
  subst hx hm
  exact ⟨_, ⟨b', hp, _, g, fe, rfl, hs.trans sa, af, hin, rm.free, l, u, k, hgas⟩, run⟩

/-- `head(group)` (entry 89) for every group, with the free pointer inside memory:
`headPubEvery_fwd`. -/
theorem headPubAll_fwd {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89 (Ret1 L 23000 M S G) :=
  headPubEvery_fwd fork gh hLb wf fp al hL hM hf lo (by omega) room gas

/-- `head(group)` with the returned head's words. -/
theorem headPubAll_known {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hg : gN < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89
      (RetHead L 23000 M S G f 4384 b
        (headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget)) gN)) := by
  obtain ⟨o, p, run⟩ := headPubAll_fwd (gN := gN) (tag := tag) fork gh hLb wf fp al hL hM hf lo fin room gas
  obtain ⟨b', x, m, g, rfl, af, hgas⟩ := p
  obtain ⟨a, m', g', hp, fe, sa, eq, hin, rm, l, u, k⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg (SFunc.RunExact.toRun run)
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hm := St.memory_inj eq
  have hs := St.state_inj eq
  subst hx hm
  exact ⟨_, ⟨b', hp, _, g, fe, rfl, hs.trans sa, af, hin, rm.free, l, u, k, hgas⟩, run⟩

/-- `head(uint64(dest >> 64))`, as `editDigest` calls it: the head is edit's `headOf`. -/
theorem headOf_known {dest f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (dest / 2^64 % 2^64) :: tag :: S) M G) t_0f90_c89
      (RetHead L 23000 M S G f 4384 b (Edit.headOf s b dest)) :=
  headPubAll_known fork gh (Nat.mod_lt _ (by decide)) hLb wf fp al hL hM hf lo fin room gas

end Blanc.Lift.FlatSafeOwner.Live.Update
