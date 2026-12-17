import FlatV.ResetEffect
import FlatV.RetireBridge

/-! The reset call in the deadline model: the consent both signatures cover, the call
with its two signed deadlines, the state it leads to, and the digest law: the digest the
bytecode signs for either role is the model's digest of the consent. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}

/-- The successor's row (`next.row`). -/
def heir (s : Sevm) : Agile.Row := ⟨cdw s 68 / 2^64,cdw s 68 % 2^64⟩

theorem rowId_heir (s : Sevm) : rowId (heir s) = cdw s 68 := by
  unfold rowId heir
  dsimp only
  omega

def plan (s : Sevm) : Reconcile.Plan :=
  ⟨cdw s 36,(heir s).group,(heir s).id,cdw s 100,cdw s 132⟩

def consent (s : Sevm) (m : Agile.State) : Reconcile.Consent :=
  ⟨ownerOf s,chainOf s,m.ledger.current.base.era,(actor s).group,(actor s).id,
    m.ledger.current.base.book (actor s).group,plan s⟩

/-- The release and acceptance proofs as calldata bytes. -/
def releaseBytes (s : Sevm) : Bytes := bytesAt s (releasePos s)
def acceptBytes (s : Sevm) : Bytes := bytesAt s (acceptPos s)

/-- The model's reset call: the consent and the two signed deadlines with their proofs. -/
def action (s : Sevm) (m : Agile.State) : Deadline.Action :=
  .reset (consent s m) ⟨releaseDeadline s,(releaseBytes s).map UInt8.toNat⟩
    ⟨acceptDeadline s,(acceptBytes s).map UInt8.toNat⟩

def managerKey (s : Sevm) := firstKey (cdw s 100) (cdw s 132)

def newGroup (s : Sevm) : Local.Group :=
  ⟨0,[((heir s).id,some (managerKey s))]⟩

/-- The state after the reset: a fresh book with the successor as the only manager. -/
def next (s : Sevm) (m : Agile.State) : Agile.State :=
  let p := plan s
  let history := extend m.ledger (actor s).group (actor s).id .release [(.acceptance,scheme p.key)]
  ⟨⟨Recovery.idle (Reconcile.clean p),Flat.Policy.singleton p history⟩,
    Agile.afterReset m.catalog (scheme p.key)⟩

/-- `keccak256(abi.encode(head, next, deadline))` of the consent's expected group. -/
def modelBody (s : Sevm) (c : Codec) (m : Agile.State) (deadline : Nat) : Nat :=
  let h := (consent s m).expected
  Hk (be 32 (c.head (actor s).group h) ++ be 32 h.epoch ++ be 32 h.writes.length ++
    be 32 (plan s).height ++ be 32 (rowId (heir s)) ++ be 32 (plan s).verifier ++ be 32 (plan s).pk ++
    be 32 deadline)

/-- `resetDigest(signer, role, plan, deadline)` of the model's consent (role 0 release, 1 acceptance). -/
def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) (role deadline : Nat) : Nat :=
  statementWord s (c.plan m.ledger.current.base.era) (role+4) (rowId (actor s))
    (c.stamp m.ledger (actor s) g) (modelBody s c m deadline)

/-- The codec's head of the genesis group is the head `_head` computes in era 1. -/
def GenesisHead (c : Codec) : Prop :=
  c.head 0 (firstGroup genesisId c.genesis) = genesisHeadOf c.genesis

/-- `_head(era(), g)` is the layout's head view. -/
theorem headOf_view (hash : c.slot = mapSlot) (key : genesisMaterial s b = c.genesis) (gh : GenesisHead c)
    (z : Nat) :
    Edit.headOf s b z = ⟨(headAt c (words s b) (z / 2^64 % 2^64)).digest,
      (headAt c (words s b) (z / 2^64 % 2^64)).epoch, (headAt c (words s b) (z / 2^64 % 2^64)).writes⟩ := by
  have hera := eraOf_words s b
  have smod (i : Nat) : sto b s.currentTarget i % 2^256 = sto b s.currentTarget i :=
    Nat.mod_eq_of_lt (sto_lt ..)
  have k0 : groupWords c (words s b) (z / 2^64 % 2^64) 0 =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64)) := by
    simp only [groupWords, groups, hash, hera]
    rw [atOffset s b]
    rfl
  have k1 : groupWords c (words s b) (z / 2^64 % 2^64) 1 =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) := by
    simp only [groupWords, groups, hash, hera]
    rw [atOffset s b]
    rfl
  have dig : headDigest.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64)) := by
    simp only [headDigest, Field.read, k0, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, smod]
  have ep : headEpoch.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64 := by
    simp only [headEpoch, Field.read, k1, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  have wr : headWrites.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) / 2^64 % 2^64 := by
    simp only [headWrites, Field.read, k1, Nat.reduceMul]
  have cr : created.read (words s b) = createdWord (sto b s.currentTarget) := by
    simp only [created, Field.read, createdWord, words, Nat.reducePow, Nat.reduceMul]
  unfold Edit.headOf headAt headWords GenesisHead at *
  dsimp only
  rw [dig, ep, wr, cr, hera, key, gh]
  by_cases h : eraWord (sto b s.currentTarget) = 1 ∧ z / 2^64 % 2^64 = 0 ∧
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) / 2^64 % 2^64 = 0 ∧
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64 = 0 ∧
      createdWord (sto b s.currentTarget) ≠ 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The digest the bytecode signs for either role is the model's digest of the consent. -/
theorem digest_law {k : Credential} {g : Local.Group} {v : Scheme} (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (gh : GenesisHead c) (signer : cdw s 4 < 2^128)
    (rep : RepAt c (words s b) m (actor s) v)
    (row : Agile.row m (actor s) = some (k,g)) (role deadline : Nat) :
    resetHash s b role deadline = modelDigest s c m g role deadline := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  have pl : planWord s b % 2^256 = c.plan m.ledger.current.base.era := by
    rw [← rep.plan]
    unfold planWord planOf
    by_cases z : sto b s.currentTarget 0 % 2^64 = 0
    · have z' : era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_left z, ite_eq_left z', genesis.key, Nat.mod_eq_of_lt (by unfold genesisPlanOf; exact Hk_lt _)]
      exact genesis.plan.symm
    · have z' : ¬ era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_right z, ite_eq_right z']
      simp only [Flat.Storage.planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  have st : (rowView s b (cdw s 4)).stamp % 2^256 = c.stamp m.ledger (actor s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b _)]
    exact corr.2.2.1
  have grp : cdw s 4 / 2^64 % 2^64 = (actor s).group := by
    simp only [actor]; omega
  have hv := headOf_view (s := s) (b := b) hash genesis.key gh (cdw s 4)
  rw [grp, rep.digest, rep.writes, headAt_epoch, rep.groupEpoch] at hv
  unfold resetHash modelDigest modelBody resetBody consent
  dsimp only
  rw [pl, st, rowId_actor, rowId_heir, hv]
  rfl

end Blanc.Lift.FlatSafeOwner.Reset
