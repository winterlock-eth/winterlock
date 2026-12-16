import OwnerEvm.WordEncoding
import FlatV.ConfigGate
import FlatV.EditDigest
import FlatV.ResetDigest
import FlatV.ResetFront
import FlatV.EditFront
import FlatV.SignResult

/-! Binding of the seven statements hashed by the compiled owner. Every one is
`_statementOf(op, signer, stamp, body)`: the domain (plan hash, chain, owner),
the operation code, the signer row, its registration stamp and the hash of an
ABI-encoded body that ends with the signed deadline (approvals carry none).
The signed fields stop at the profile ID, plan, stamp, head and Safe digest
commitments. Different openings of one such commitment are a separate question. -/
namespace Blanc.Lift.FlatSafeOwner.Encoding
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 250000

inductive Role
  | configure | grant | possession | retire | release | accept | approval

def Role.tag : Role → Nat
  | .configure => 0
  | .grant => 1
  | .possession => 2
  | .retire => 3
  | .release => 4
  | .accept => 5
  | .approval => 6

private theorem tag_inj {x y : Role} : x.tag = y.tag → x = y := by
  cases x <;> cases y <;> first | exact fun _ => rfl | exact fun h => (by contradiction)

structure Message where
  domain : List Nat
  role : Role
  signer : Nat
  stamp : Nat
  body : List Nat

def Message.fields (m : Message) :=
  [Hk (OwnerEvm.words m.domain), m.role.tag, m.signer, m.stamp, Hk (OwnerEvm.words m.body)]

def Message.Fits (m : Message) : Prop :=
  (∀ x ∈ m.fields, x < 2^256) ∧ (∀ x ∈ m.domain, x < 2^256) ∧ (∀ x ∈ m.body, x < 2^256)

def Clash (x y : List Nat) : Prop :=
  OwnerEvm.words x ≠ OwnerEvm.words y ∧ Hk (OwnerEvm.words x) = Hk (OwnerEvm.words y)

def Collision (m n : Message) : Prop :=
  Clash m.fields n.fields ∨ Clash m.domain n.domain ∨ Clash m.body n.body

/-- Distinguish the three Keccak invocations without assuming collision resistance. -/
theorem Message.collision {m n : Message} (hm : m.Fits) (hn : n.Fits) (ne : m ≠ n)
    (eq : Hk (OwnerEvm.words m.fields) = Hk (OwnerEvm.words n.fields)) : Collision m n := by
  by_cases outer : OwnerEvm.words m.fields = OwnerEvm.words n.fields
  · have fields := words_inj _ _ hm.1 hn.1 outer
    simp only [Message.fields, List.cons.injEq] at fields
    obtain ⟨dom,role,signer,stamp,body,_⟩ := fields
    by_cases domain : OwnerEvm.words m.domain = OwnerEvm.words n.domain
    · by_cases payload : OwnerEvm.words m.body = OwnerEvm.words n.body
      · have d := words_inj _ _ hm.2.1 hn.2.1 domain
        have b := words_inj _ _ hm.2.2 hn.2.2 payload
        have r := tag_inj role
        cases m; cases n
        exact (ne (Message.mk.injEq .. |>.mpr ⟨d,r,signer,stamp,b⟩)).elim
      exact .inr (.inr ⟨payload,body⟩)
    exact .inr (.inl ⟨domain,dom⟩)
  exact .inl ⟨outer,eq⟩

/-- The signer row each statement names (the vote's row, else the calldata signer). -/
def signer (s : Sevm) : Role → Nat
  | .approval => Sign.row s
  | .configure | .grant | .possession | .retire | .release | .accept => cdw s 4

/-- The ABI-encoded body of each statement: the requested change, the head of the
group it concerns, and the signed deadline. -/
def payload (s : Sevm) (b : Devm) : Role → List Nat
  | .configure => [Config.targetId s, cdw s 228, Config.configDeadline s % 2^64]
  | .grant | .possession =>
    let h := Edit.headOf s b (cdw s 36)
    [cdw s 36,h.digest,h.epoch,h.writes,
      keyWord s 68 0,keyWord s 68 32,keyWord s 68 64,keyWord s 68 96,keyWord s 68 128,keyWord s 68 160,
      Edit.grantDeadline s % 2^64]
  | .retire =>
    let w := sto b s.currentTarget
    [cdw s 36 % 2^64,(headWords w (genesisMaterial s b) (eraWord w) (cdw s 36)).epoch % 2^64,
      deadlineOf s % 2^64]
  | .release =>
    let h := Edit.headOf s b (cdw s 4)
    [h.digest,h.epoch,h.writes,cdw s 36,cdw s 68,cdw s 100,cdw s 132,Reset.releaseDeadline s]
  | .accept =>
    let h := Edit.headOf s b (cdw s 4)
    [h.digest,h.epoch,h.writes,cdw s 36,cdw s 68,cdw s 100,cdw s 132,Reset.acceptDeadline s]
  | .approval =>
    [Sign.row s,Sign.account s,Sign.asked s,if Sign.kind s = 2 then 1 else 0,
      (Sign.voteNonce s).toNat,if Sign.kind s = 2 then 0 else Sign.kind s]

/-- The statement as hashed: the domain with the plan hash `planHash()` returns
(computed from the genesis key in era 1), the operation, the signer row's low 128
bits, the stamp `rowAt` returns for it (computed for the genesis row) and the body. -/
def message (s : Sevm) (b : Devm) (r : Role) : Message :=
  ⟨[0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac,chainOf s,ownerOf s,
      planWord s b % 2^256],
    r, signer s r % 2^128, (rowView s b (signer s r)).stamp % 2^256,payload s b r⟩

/-- Use the very digest functions occurring in the successful execution theorems,
each with the deadline the call signs. -/
def compiled (s : Sevm) (b : Devm) (r : Role) : Nat :=
  match r with
  | .configure => Config.configDigestWord s b (cdw s 4) (Config.targetId s) (cdw s 228) (Config.configDeadline s)
  | .grant => Edit.editHash s b 0 (Edit.grantDeadline s)
  | .possession => Edit.editHash s b 1 (Edit.grantDeadline s)
  | .retire => retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)
  | .release => Reset.resetHash s b 0 (Reset.releaseDeadline s)
  | .accept => Reset.resetHash s b 1 (Reset.acceptDeadline s)
  | .approval => Sign.signedDigest s b

theorem compiled_eq (s : Sevm) (b : Devm) (r : Role) :
    compiled s b r = Hk (OwnerEvm.words (message s b r).fields) := by
  cases r <;>
    simp only [compiled,Config.configDigestWord,Config.configBody,Edit.editHash,Edit.editBody,
      Edit.editKeyBytes,retireDigestWord,retireBody,Reset.resetHash,Reset.resetBody,Sign.signedDigest,
      Sign.approvalDigest,Sign.approvalWord,Sign.voteBytes,statementWord,domainWord,Message.fields,
      message,signer,Role.tag,payload,OwnerEvm.words,List.append_assoc,List.append_nil,Nat.reduceAdd]

private theorem head_fits (s : Sevm) (b : Devm) (dest : Nat) :
    (Edit.headOf s b dest).digest < 2^256 ∧ (Edit.headOf s b dest).epoch < 2^256 ∧
      (Edit.headOf s b dest).writes < 2^256 := by
  simp only [Edit.headOf,headWords]
  split
  · exact ⟨Hk_lt _,by norm_num,by norm_num⟩
  · exact ⟨sto_lt ..,lt_trans (Nat.mod_lt _ (by decide)) (by decide),
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private theorem payload_fits (s : Sevm) (b : Devm) (r : Role) :
    ∀ x ∈ payload s b r, x < 2^256 := by
  have narrow (x : Nat) : x % 2^64 < 2^256 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have flag : (if Sign.kind s = 2 then 1 else 0) < 2^256 := by split <;> decide
  have which : (if Sign.kind s = 2 then 0 else Sign.kind s) < 2^256 := by
    split
    · decide
    · exact cdw_lt s _
  have target : Config.targetId s < 2^256 := Config.targetId_lt s
  have addr : Sign.account s < 2^256 := B256.toNat_lt _
  have vote : (Sign.voteNonce s).toNat < 2^256 := B256.toNat_lt _
  have h36 := head_fits s b (cdw s 36)
  have h4 := head_fits s b (cdw s 4)
  cases r <;>
    simp only [payload,List.forall_mem_cons,true_and,narrow,flag,which,target,addr,vote,h36,h4,
      Sign.asked_lt,Sign.row,keyWord,Reset.releaseDeadline,Reset.acceptDeadline,Reset.deadlineAt,
      cdw_lt] <;> exact List.forall_mem_nil _

theorem fits (s : Sevm) (b : Devm) (r : Role) : (message s b r).Fits := by
  have tag : r.tag < 2^256 := by cases r <;> decide
  have src : signer s r % 2^128 < 2^256 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have stamp : (rowView s b (signer s r)).stamp % 2^256 < 2^256 := Nat.mod_lt _ (by decide)
  have plan : planWord s b % 2^256 < 2^256 := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,payload_fits s b r⟩
  · simp only [Message.fields,message,List.forall_mem_cons]
    exact ⟨Hk_lt _,tag,src,stamp,Hk_lt _,List.forall_mem_nil _⟩
  · simp only [message,List.forall_mem_cons]
    exact ⟨by decide,B256.toNat_lt _,B256.toNat_lt _,plan,List.forall_mem_nil _⟩

variable {s t : Sevm} {b d : Devm} {r q : Role}

/-- Covers distinct signed fields within the same role as well as across roles. -/
theorem digest_collision (ne : message s b r ≠ message t d q)
    (eq : compiled s b r = compiled t d q) : Collision (message s b r) (message t d q) := by
  rw [compiled_eq,compiled_eq] at eq
  exact Message.collision (fits ..) (fits ..) ne eq

/-- Separate roles always have different *outer* encodings, even if an inner
digest is repeated. The two calls need not share an owner, chain or storage. -/
theorem cross_role (ne : r ≠ q) (eq : compiled s b r = compiled t d q) :
    Clash (message s b r).fields (message t d q).fields := by
  rw [compiled_eq,compiled_eq] at eq
  refine ⟨fun same => ne (tag_inj ?_),eq⟩
  have fields := words_inj _ _ (fits s b r).1 (fits t d q).1 same
  simp only [Message.fields,List.cons.injEq] at fields
  exact fields.2.1

end Blanc.Lift.FlatSafeOwner.Encoding
