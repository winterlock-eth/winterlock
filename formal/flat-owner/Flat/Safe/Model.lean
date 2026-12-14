import Flat.Local.Validity

/-! A projection of one Safe's ordinary execTransaction path. A proposal
names the nonce its signatures expect. In the actual call the Safe builds
the hash using the current nonce. A mismatched signed proposal models a
failed check, assuming domain binding. No modules or arbitrary storage writes. -/
namespace Flat.Safe

structure Tx where
  account : Account
  nonce : Nat
  body : Nat -- symbolic encoding of the other nine SafeTx fields
deriving DecidableEq

structure Vote where
  owner : Nat
  group : Nat
  stamp : Local.Group
  query : Query

structure Rules where
  account : Account
  owners : List Nat
  threshold : Nat
  digest : Tx → Nat
  -- Abstract other owners. Winterlock's vote is instantiated below.
  verify : Tx → Vote → Bool

def winterlock (w : Local.Rules) (b : Local.Book) (hash : Tx → Nat)
    (tx : Tx) (v : Vote) : Bool :=
  match v.query.purpose with
  | .msg => false
  | .tx n _ =>
    decide (v.query.account = tx.account ∧ n = tx.nonce ∧ v.query.hash = hash tx) &&
      Local.accepts w v.owner tx.account.chain b v.group v.stamp v.query

/-- Model the required signature prefix after decoding owner addresses.
Strict order rules out counting two credentials of one owner twice. -/
def check (w : Rules) (tx : Tx) (votes : List Vote) : Bool :=
  let vs := votes.take w.threshold
  decide (tx.account = w.account ∧ 0 < w.threshold ∧ vs.length = w.threshold ∧
    (vs.map Vote.owner).Pairwise (· < ·)) &&
    vs.all (fun v => w.owners.contains v.owner && w.verify tx v)

structure Attempt where
  tx : Tx
  votes : List Vote
  innerSuccess : Bool
  -- safeTxGas or gasPrice is nonzero
  allowsFailure : Bool
  -- All other conditions, including guard checks and any refund, pass.
  otherChecks : Bool

def commits (w : Rules) (nonce : Nat) (a : Attempt) : Bool :=
  decide (a.tx.nonce = nonce) && check w a.tx a.votes && a.otherChecks &&
    (a.innerSuccess || a.allowsFailure)

def advance (w : Rules) (nonce : Nat) (a : Attempt) : Nat :=
  if commits w nonce a then nonce + 1 else nonce

/-- Allow arbitrary intervening attempts with changing verification facts
for this account, on one forward history with no nonce wrap. -/
inductive Run (account : Account) : Nat → Nat → Prop where
  | refl (n : Nat) : Run account n n
  | step {n m : Nat} (w : Rules) (a : Attempt) :
    Run account n m → w.account = account → Run account n (advance w m a)

variable {w : Rules} {n m : Nat} {a z : Attempt}

theorem committed (h : commits w n a = true) :
    a.tx.nonce = n ∧ check w a.tx a.votes = true ∧ a.tx.account = w.account ∧
    a.otherChecks = true ∧ (a.innerSuccess = true ∨ a.allowsFailure = true) ∧
    advance w n a = n + 1 := by
  have next : advance w n a = n + 1 := by simp [advance,h]
  simp only [commits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hn,hc⟩,ho⟩,hi⟩ := h
  refine ⟨hn,hc,?_,ho,hi,next⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1

theorem once_per_owner {tx : Tx} {vs : List Vote} (h : check w tx vs = true) :
    ((vs.take w.threshold).map Vote.owner).Nodup := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.2.imp (fun lt => Nat.ne_of_lt lt)

theorem monotone {account : Account} (r : Run account n m) : n ≤ m := by
  induction r with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ ih => unfold advance; split <;> omega

theorem only_one_commit {v : Rules} (h : commits w n a = true)
    (run : Run w.account (advance w n a) m) (same : z.tx.nonce = a.tx.nonce)
    (_ : v.account = w.account) : commits v m z = false := by
  have le := monotone run
  obtain ⟨ha,_,_,_,_,hn⟩ := committed h
  have ne : z.tx.nonce ≠ m := by omega
  simp [commits,ne]

theorem reverted (h : commits w n a = false) : advance w n a = n := by
  simp [advance,h]

end Flat.Safe
