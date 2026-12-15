import OwnerEvm.WordEncoding
import FlatV.ConfigBegin
import FlatV.ConfigDigest
import FlatV.EditDigest
import FlatV.ResetDigest
import FlatV.SignResult

/-! Binding of the seven statements hashed by the compiled owner. The signed
fields stop at the profile ID, plan, stamp, head and Safe digest commitments.
Different openings of one such commitment are a separate question. -/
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

def signer (s : Sevm) : Role → Nat
  | .approval => Sign.row s
  | .configure | .grant | .possession | .retire | .release | .accept => cdw s 4

def payload (s : Sevm) (w : Nat → Nat) : Role → List Nat
  | .configure => [Config.targetId s, cdw s 228]
  | .grant | .possession =>
    let k := Edit.editHeadSlot s w
    [cdw s 36,w k,w (k+1) % 2^64,w (k+1) / 2^64 % 2^64,
      keyWord s 68 0,keyWord s 68 32,keyWord s 68 64,keyWord s 68 96,keyWord s 68 128,keyWord s 68 160]
  | .retire => [cdw s 36,oldEpoch w (cdw s 36)]
  | .release | .accept =>
    let k := Reset.resetHeadSlot s w
    [w k,w (k+1) % 2^64,w (k+1) / 2^64 % 2^64,cdw s 36,cdw s 68,cdw s 100,cdw s 132]
  | .approval =>
    [Sign.row s,Sign.account s,Sign.asked s,if Sign.kind s = 2 then 1 else 0,
      (Sign.voteNonce s).toNat,if Sign.kind s = 2 then 0 else Sign.kind s]

def message (s : Sevm) (b : Devm) (r : Role) : Message :=
  let w := sto b s.currentTarget
  ⟨[0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac,chainOf s,ownerOf s,w 1],
    r, signer s r, (lookupData w (signer s r)).stamp,payload s w r⟩

/-- Use the very digest functions occurring in the successful execution theorems. -/
def compiled (s : Sevm) (b : Devm) (r : Role) : Nat :=
  let w := sto b s.currentTarget
  match r with
  | .configure => Config.configHash s w (Config.targetId s)
  | .grant => Edit.editHash s w 0
  | .possession => Edit.editHash s w 1
  | .retire => retirementHash s (w 1) (lookupData w (cdw s 4)).stamp (oldEpoch w (cdw s 36))
  | .release => Reset.resetHash s w 0
  | .accept => Reset.resetHash s w 1
  | .approval => Sign.signedDigest s b

theorem compiled_eq (s : Sevm) (b : Devm) (r : Role) :
    compiled s b r = Hk (OwnerEvm.words (message s b r).fields) := by
  cases r <;>
    simp only [compiled,Config.configHash,Edit.editHash,Edit.signedHash,Edit.editBody,Edit.editKeyBytes,
      retirementHash,Reset.resetHash,Reset.resetBody,Sign.signedDigest,Sign.approvalDigest,Sign.voteBytes,
      FlatSafeOwner.words,statementWord,domainWord,Message.fields,message,signer,Role.tag,payload,
      OwnerEvm.words,List.append_assoc,List.append_nil,Nat.reduceAdd]

private theorem payload_fits (s : Sevm) (b : Devm) (r : Role) :
    ∀ x ∈ payload s (sto b s.currentTarget) r, x < 2^256 := by
  have narrow (x : Nat) : x % 2^64 < 2^256 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have flag : (if Sign.kind s = 2 then 1 else 0) < 2^256 := by split <;> decide
  have which : (if Sign.kind s = 2 then 0 else Sign.kind s) < 2^256 := by
    split
    · decide
    · exact cdw_lt s _
  have target : Config.targetId s < 2^256 := by unfold Config.targetId profileHash; exact Hk_lt _
  have addr : Sign.account s < 2^256 := B256.toNat_lt _
  have vote : (Sign.voteNonce s).toNat < 2^256 := B256.toNat_lt _
  cases r <;>
    simp only [payload,List.forall_mem_cons,true_and,narrow,flag,which,target,addr,vote,
      Sign.asked_lt,Sign.row,oldEpoch,keyWord,sto_lt,cdw_lt] <;> exact List.forall_mem_nil _

theorem fits (s : Sevm) (b : Devm) (r : Role) : (message s b r).Fits := by
  have tag : r.tag < 2^256 := by cases r <;> decide
  have src : signer s r < 2^256 := by cases r <;> simp only [signer,Sign.row,cdw_lt]
  have stamp : (lookupData (sto b s.currentTarget) (signer s r)).stamp < 2^256 := by
    simp only [lookupData]
    split_ifs
    · exact sto_lt b s.currentTarget _
    all_goals decide
  refine ⟨?_,?_,payload_fits s b r⟩
  · simp only [Message.fields,message,List.forall_mem_cons]
    exact ⟨Hk_lt _,tag,src,stamp,Hk_lt _,List.forall_mem_nil _⟩
  · simp only [message,List.forall_mem_cons]
    exact ⟨by decide,B256.toNat_lt _,B256.toNat_lt _,sto_lt ..,List.forall_mem_nil _⟩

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
