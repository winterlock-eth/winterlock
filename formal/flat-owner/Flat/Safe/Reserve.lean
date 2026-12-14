import Flat.Safe.Model
import Device.OneTime

/-! One shared, serialized reservation log per actual WOTS tree secret.
OneTime's "sign" event here publishes a receipt for a digest, before
any WOTS signing. No WOTS secret is needed by this service. The client
can use any prior authenticated receipt, including one in a backup. -/
namespace Flat.Safe.Reserve
open Device.OneTime

abbrev Log := Dev Nat
abbrev Receipt := Device.OneTime.Sig Nat

def record (d : Log) (n digest : Nat) : Option Log :=
  match Device.OneTime.decide d.mem n digest with
  | .refuse _ => none
  | .sign _ => some d
  | .write u =>
    if d.stopped then none else
    match read d.mem u with
    | .error _ => none
    | .ok t => some { d with stored := d.stored ++ [u], mem := t }

/-- The entire request is serialized. A lost reply still leaves a record.
A stopped or damaged service may refuse further requests. -/
def reserve (d : Log) (n digest : Nat) : Option (Log × Receipt) := do
  if d.damaged then none else
  let m ← record d n digest
  match Device.OneTime.decide m.mem n digest with
  | .sign i =>
    let r : Receipt := ⟨n,i,digest⟩
    some ({ m with out := m.out ++ [r] }, r)
  | _ => none

variable {d m : Log} {n dg : Nat} {r : Receipt}

theorem recorded (hd : d.damaged = false) (h : record d n dg = some m) :
    Reach d m ∧ m.damaged = false := by
  unfold record at h
  split at h
  · contradiction
  · cases Option.some.inj h; exact ⟨.refl _,hd⟩
  · rename_i u hu
    cases hs : d.stopped with
    | true => simp [hs] at h
    | false =>
      cases hr : read d.mem u with
      | error => simp [hs,hr] at h
      | ok t =>
        simp [hs,hr] at h
        subst m
        have step := Step.write d n dg u t hd hs hu hr
        rw [hs] at step
        exact ⟨.step (.refl _) step,hd⟩

theorem issued (h : reserve d n dg = some (m,r)) :
    Reach d m ∧ r ∈ m.out ∧ r.nonce = n ∧ r.digest = dg := by
  cases hd : d.damaged with
  | true => simp [reserve,hd] at h
  | false =>
    cases hr : record d n dg with
    | none => simp [reserve,hd,hr] at h
    | some t =>
      obtain ⟨run,healthy⟩ := recorded hd hr
      cases hs : Device.OneTime.decide t.mem n dg <;> simp [reserve,hd,hr,hs] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.step run (.sign t n dg _ healthy hs),by simp,rfl,rfl⟩

/-- A receipt must refer to the same actual tree, index, nonce and digest.
Tree identity is implicit in this single-log model. A backup may replay
a receipt but cannot substitute a different digest or key. -/
structure Release where
  tx : Tx
  index : Nat

def ticket (hash : Tx → Nat) (a : Release) : Receipt :=
  ⟨a.tx.nonce,a.index,hash a.tx⟩

/-- 'out' includes every signature made, even one never submitted. A client
may have any local history. Only the authenticated receipt gates signing.
Safe progression and even rewinds leave the independent log untouched. -/
inductive History (hash : Tx → Nat) (tree : Tree Nat) : Log → Nat → List Release → Prop where
  | initial (nonce : Nat) : History hash tree (Dev.new tree) nonce []
  | service {log log' nonce out} : History hash tree log nonce out →
      Reach log log' → History hash tree log' nonce out
  | sign {log nonce out} (a : Release) : History hash tree log nonce out →
      ticket hash a ∈ log.out → History hash tree log nonce (a :: out)
  | execute {log nonce out} (w : Rules) (a : Attempt) : History hash tree log nonce out →
      History hash tree log (advance w nonce a) out
  | rewind {log nonce out} (earlier : Nat) : History hash tree log nonce out →
      earlier ≤ nonce → History hash tree log earlier out

theorem keeps (run : Reach d m) (hr : r ∈ d.out) : r ∈ m.out := by
  induction run with
  | refl => exact hr
  | step _ hs ih => cases hs <;> simp_all

variable {hash : Tx → Nat} {tree : Tree Nat} {out : List Release}

theorem backed (h : History hash tree d n out) :
    Reach (Dev.new tree) d ∧ ∀ a ∈ out, ticket hash a ∈ d.out := by
  induction h with
  | initial => exact ⟨.refl _,by simp⟩
  | service _ run ih =>
    refine ⟨?_,fun a ha => keeps run (ih.2 a ha)⟩
    have start := ih.1
    clear ih
    induction run with
    | refl => exact start
    | step _ hs prev => exact .step prev hs
  | sign a _ hr ih =>
    refine ⟨ih.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | rest
    · exact hr
    · exact ih.2 b rest
  | execute _ _ _ ih => exact ih
  | rewind _ _ _ ih => exact ih

theorem no_reuse (h : History hash tree d n out) {a b : Release}
    (ha : a ∈ out) (hb : b ∈ out) (same : a.index = b.index) :
    hash a.tx = hash b.tx := by
  obtain ⟨run,cert⟩ := backed h
  exact (safe tree run).1 _ (cert a ha) _ (cert b hb) same

theorem two_digests (h : History hash tree d n out) {a b c : Release}
    (ha : a ∈ out) (hb : b ∈ out) (hc : c ∈ out)
    (ab : a.tx.nonce = b.tx.nonce) (ac : a.tx.nonce = c.tx.nonce) :
    hash a.tx = hash b.tx ∨ hash a.tx = hash c.tx ∨ hash b.tx = hash c.tx := by
  obtain ⟨run,cert⟩ := backed h
  exact two_per_nonce tree run (cert a ha) (cert b hb) (cert c hc) ab ac

/-- A successful reservation suffices to produce an actual release in the
model. No additional device or Safe state has to change before signing. -/
theorem reserve_and_sign (h : History hash tree d n out) {tx : Tx}
    (ok : reserve d tx.nonce (hash tx) = some (m,r)) :
    History hash tree m n (⟨tx,r.index⟩ :: out) := by
  obtain ⟨run,hr,hn,hd⟩ := issued ok
  apply History.sign _ (.service h run)
  have he : ticket hash ⟨tx,r.index⟩ = r := by
    cases r
    simp_all [ticket]
  rwa [he]

/-- Every saved receipt fixes its digest on every forward continuation,
even if the original client never received the response. -/
theorem permanent {later : Log} {other : Receipt} {dg' : Nat}
    (start : Reach (Dev.new tree) d)
    (first : reserve d n dg = some (m,r))
    (run : Reach m later) {finalLog : Log}
    (second : reserve later n dg' = some (finalLog,other))
    (same : r.index = other.index) : dg = dg' := by
  obtain ⟨ra,ha,_,da⟩ := issued first
  obtain ⟨rb,hb,_,db⟩ := issued second
  have join : ∀ {x y z : Log}, Reach x y → Reach y z → Reach x z := by
    intro x y z xy yz
    induction yz with
    | refl => exact xy
    | step _ hs ih => exact .step ih hs
  have safeLog := (safe tree (join (join (join start ra) run) rb)).1
  exact da.symm.trans ((safeLog _ (keeps rb (keeps run ha)) _ hb same).trans db)

end Flat.Safe.Reserve
