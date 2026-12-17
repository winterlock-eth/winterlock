import FlatV.MemberRelay
import FlatV.ViewFlags
import FlatV.ViewPlan
import FlatV.ViewActivity
import FlatV.ViewRetired
import FlatV.ViewRow
import FlatV.ViewHistory
import FlatV.ViewHead
import FlatV.ViewProfile
import FlatV.ViewDigest
import FlatV.ViewGrant
import FlatV.ViewConfigureDigest
import FlatV.ViewRetireDigest
import FlatV.ViewApprovalDigest

/-! The 19 getters at the member's entry: each implementation-entry result of views/ in the
delegated frame, relayed by the proxy (`view_relay`). The premises read only the calldata and
the member's storage and code, which the delegated frame shares (`delegated`), so they are
stated on the member's call. Each gas premise is the implementation's with the proxy's
overhead for the answer's length (`memberGas`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward Views FlatProxy Migration MemberCall
open Flat.Storage (Profile builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {x : MemberCall}

theorem boolWord_length (v : Nat) : (boolWord v).length = 32 := word_length _

theorem abiRow_length (r : RowData) : (abiRow r).length = 288 := by
  simp [abiRow, rowWords, be_length]

theorem abiHead_length (h : HeadWords) : (abiHead h).length = 96 := by
  simp [abiHead, be_length]

theorem abiProfile_length (q : Profile) : (abiProfile q).length = 192 := by
  simp [abiProfile, be_length]

/-- The delegated frame reads the same storage words, code and calldata, so the storage
premises carry over from the member's call. -/
theorem genesis_inner (gh : GenesisHashes x.s x.b) : GenesisHashes x.inner x.start :=
  ⟨gh.fact, gh.stamp⟩

theorem history_inner (hh : HistoryHashes x.s x.b) : HistoryHashes x.inner x.start :=
  ⟨genesis_inner hh.genesis, hh.date⟩

theorem fits_inner {off : Nat} (f : Edit.Fits x.s off) : Edit.Fits x.inner off :=
  ⟨f.account, f.first, f.depth, f.mask⟩

theorem active_iff (id : Nat) : Active x.inner x.start id ↔ Active x.s x.b id := by
  rw [Active.state (s := x.inner) (a := x.start) (b := x.b) rfl id]
  unfold Active Observed
  exact ⟨fun ⟨⟨a, u⟩, o⟩ => ⟨⟨a, u⟩, o⟩, fun ⟨⟨a, u⟩, o⟩ => ⟨⟨a, u⟩, o⟩⟩

theorem active_word (id : Nat) :
    boolWord (if Active x.inner x.start id then 1 else 0) = boolWord (if Active x.s x.b id then 1 else 0) := by
  by_cases h : Active x.s x.b id
  · rw [ite_eq_left ((active_iff id).mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt (active_iff id).mp h), ite_eq_right h]

/-- A getter's implementation-entry result in the delegated frame (`impl`), given the gas
`memberGas` forwards, is the member's unique successful run with the same answer and
storage and no error. -/
theorem view_relay {fuel n : Nat} {out : Bytes} (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork)
    (bound : x.s.data.length < 2^256) (len : out.length = n) (small : n < 2^256)
    (gas : memberGas x.s x.b fuel n ≤ x.b.gasLeft)
    (impl : fuel ≤ x.start.gasLeft → ∃ raw, Nonempty (Exec 0 x.inner x.start (.ok raw)) ∧
      raw.output = out ∧ raw.getStor = x.start.getStor ∧ ∀ o, Exec 0 x.inner x.start o → o = .ok raw) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = out ∧ post.getStor = x.b.getStor ∧
      post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post := by
  obtain ⟨paid, fuel', -, after⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, o, st, -⟩ := impl fuel'
  have l : raw.output.length = n := by
    rw [o]
    exact len
  obtain ⟨post, exec, o', state, err, -, unique⟩ :=
    relay ok fork bound paid run (by rw [l]; exact small) (by rw [l]; exact after)
  exact ⟨post, exec, o'.trans o, (fromState state).trans st, err, unique⟩

/-- `Views.flag` at the member's entry. -/
theorem flag (right : Right) (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork)
    (value : x.s.value = 0) (lo : 4 ≤ x.s.data.length) (hi : x.s.data.length < 2^256)
    (sel : cdw x.s 0 / 2^224 = right.selector) (gas : memberGas x.s x.b 510 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = toU8 (be 32 right.bit) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.flag (s := x.inner) (b := x.start) right rfl ⟨rfl, rfl⟩ fork value lo hi sel g

/-- `Views.planHash` at the member's entry. -/
theorem planHash (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 4 ≤ x.s.data.length) (hi : x.s.data.length < 2^256) (sel : cdw x.s 0 / 2^224 = planSelector)
    (gas : memberGas x.s x.b 7500 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = toU8 (be 32 (planWord x.s x.b)) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.planHash (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value lo hi sel g

/-- `Views.era` at the member's entry. -/
theorem era (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 4 ≤ x.s.data.length) (hi : x.s.data.length < 2^256) (sel : cdw x.s 0 / 2^224 = eraSelector)
    (gas : memberGas x.s x.b 2600 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (eraWord (sto x.b x.s.currentTarget))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.era (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value lo hi sel g

/-- `Views.active` at the member's entry. -/
theorem active (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = activeSelector) (gas : memberGas x.s x.b 44000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = boolWord (if Active x.s x.b (cdw x.s 4) then 1 else 0) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (boolWord_length _) (by decide) gas fun g => by
    obtain ⟨raw, run, o, st, u⟩ := Views.active (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel g
    exact ⟨raw, run, o.trans (active_word _), st, u⟩

/-- `Views.retired` at the member's entry. -/
theorem retired (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = retiredSelector) (gas : memberGas x.s x.b 3100 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = boolWord (sto x.b x.s.currentTarget (mapSlot (cdw x.s 4) 5) / 2^64 % 256) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (boolWord_length _) (by decide) gas fun g =>
    Views.retired (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value lo hi sel g

/-- `Views.rowAt_succeeds` at the member's entry. -/
theorem rowAt_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255) (sel : cdw x.s 0 / 2^224 = rowSelector)
    (width : cdw x.s 4 < 2^128) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 30000 288 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = abiRow (rowView x.s x.b (cdw x.s 4)) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (abiRow_length _) (by decide) gas fun g =>
    Views.rowAt_succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel width (genesis_inner gh) g

/-- `Views.historyRoot_succeeds` at the member's entry. -/
theorem historyRoot_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork)
    (value : x.s.value = 0) (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = historySelector) (width : cdw x.s 4 < 2^128) (hh : HistoryHashes x.s x.b)
    (gas : memberGas x.s x.b 28000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (Edit.historyOf x.s x.b (cdw x.s 4))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.historyRoot_succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel width (history_inner hh) g

/-- `Views.head` at the member's entry. -/
theorem head (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255) (sel : cdw x.s 0 / 2^224 = headSelector)
    (width : cdw x.s 4 < 2^64) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 25000 96 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = abiHead (headView x.s x.b (cdw x.s 4)) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (abiHead_length _) (by decide) gas fun g =>
    Views.head (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel width (genesis_inner gh) g

/-- `Views.profileOf` at the member's entry. -/
theorem profileOf (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 36 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = profileSelector) (gas : memberGas x.s x.b 18000 192 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = abiProfile (profileWord (sto x.b x.s.currentTarget) (cdw x.s 4)) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (abiProfile_length _) (by decide) gas fun g =>
    Views.profileOf (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value lo hi sel g

/-- `Views.editDigest` at the member's entry. -/
theorem editDigest (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 324 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = editDigestSelector) (signer : cdw x.s 4 < 2^128)
    (target : cdw x.s 36 < 2^128) (fits : Edit.Fits x.s 68) (possession : cdw x.s 260 < 2)
    (deadline : cdw x.s 292 < 2^64) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 80000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (Edit.editHash x.s x.b (cdw x.s 260) (cdw x.s 292))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.editDigest (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel signer target (fits_inner fits) possession deadline (genesis_inner gh) g

/-- `Views.resetDigest` at the member's entry. -/
theorem resetDigest (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 228 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = resetDigestSelector) (signer : cdw x.s 4 < 2^128)
    (era : cdw x.s 36 < 2^64) (row : cdw x.s 68 < 2^128) (accepting : cdw x.s 164 < 2)
    (deadline : cdw x.s 196 < 2^64) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 74000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (Reset.resetHash x.s x.b (cdw x.s 164) (cdw x.s 196))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.resetDigest (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel signer era row accepting deadline (genesis_inner gh) g

/-- `Views.configureDigest` at the member's entry. -/
theorem configureDigest (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 132 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = configureDigestSelector) (signer : cdw x.s 4 < 2^128)
    (enable : cdw x.s 68 < 2) (deadline : cdw x.s 100 < 2^64) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 44000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (Config.configDigestWord x.s x.b (cdw x.s 4) (cdw x.s 36) (cdw x.s 68) (cdw x.s 100))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.configureDigest (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel signer enable deadline (genesis_inner gh) g

/-- `Views.retireDigest` at the member's entry. -/
theorem retireDigest (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 100 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = retireDigestSelector) (signer : cdw x.s 4 < 2^128)
    (group : cdw x.s 36 < 2^64) (deadline : cdw x.s 68 < 2^64) (gh : GenesisHashes x.s x.b)
    (gas : memberGas x.s x.b 69000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (retireDigestWord x.s x.b (cdw x.s 4) (cdw x.s 36) (cdw x.s 68))) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.retireDigest (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel signer group deadline (genesis_inner gh) g

/-- `Views.approvalDigest` at the member's entry. -/
theorem approvalDigest (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (lo : 196 ≤ x.s.data.length) (hi : x.s.data.length < 2^255)
    (sel : cdw x.s 0 / 2^224 = approvalDigestSelector) (row : cdw x.s 4 < 2^128)
    (voter : cdw x.s 36 < 2^160) (support : cdw x.s 100 < 2) (kind : cdw x.s 164 < 2^8)
    (gh : GenesisHashes x.s x.b) (gas : memberGas x.s x.b 50000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧
      post.output = toU8 (be 32 (approvalDigestWord x.s x.b)) ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ o, Exec 0 x.s x.b o → o = .ok post :=
  view_relay ok fork (by omega) (word_length _) (by decide) gas fun g =>
    Views.approvalDigest (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork value lo hi sel row voter support kind (genesis_inner gh) g

end Blanc.Lift.FlatSafeOwner.Live.Member
