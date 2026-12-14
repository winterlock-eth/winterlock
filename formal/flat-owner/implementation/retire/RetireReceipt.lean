import FlatV.RetireAuthority

/-! Concrete call, canonical ABI, and the remaining interpretation laws.
Only the external adapter law relates a successful answer to Env.verify. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}


def keyMemory (m : Mem) (p : B256) := (probe (probe m p 5).2 p 6).2

def profileFree (m : Mem) (p : B256) :=
  (probe (heightAt (keyMemory m p) p).2 p 4).2.read 64 32

def profileSlot (m : Mem) (p : B256) :=
  kec (probe (heightAt (keyMemory m p) p).2 p 4).1

def invocationBytes (s : Sevm) (m : Mem) (p digest : B256) (after : Devm) :=
  let keys := keyMemory m p
  payload s after.memory (profileFree m p).1.toB256 (materialAt keys p).1.toB256 digest
    (Nat.toB256 0) (heightAt keys p).1.toB256 (proofPtr s) (proofLen s)

structure Invocation (s : Sevm) (b : Devm) where
  row : Devm
  ptr : B256
  result : Devm
  digest : B256
  after : Devm
  same : row.getStor = b.getStor
  read : RowRead s row (Nat.toB256 (cdw s 4)) ptr
  hash : ∃ gas t tail, SFunc.Run prog s (St row (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: tail)
    (keyPtr row ptr).2 gas) t_0a32_c70 (.returned result) ∧ result.stack = digest :: tail
  storage : result.getStor = row.getStor
  bound : (proofLen s).toNat ≤ 32768
  profile : let key := (keyPtr row ptr).1.toB256
            let free := profileFree result.memory key
            ∃ u v gas t tail, u.getStor = result.getStor ∧ v.getStor = u.getStor ∧
              SFunc.Run prog s (St v (free.1.toB256 :: t :: tail)
                (profileImage s u free.2 free.1.toB256 (profileSlot result.memory key)) gas)
                t_14bd_c101 (.returned after) ∧ Good after ∧ after.getStor = v.getStor
  answer : let key := (keyPtr row ptr).1.toB256
           StaticAnswered s after (adapterAt after.memory (profileFree result.memory key).1.toB256).1.toB256.toAdr
             (invocationBytes s result.memory key digest after) (toU8 (be 32 1))

theorem invocation (h : Checks s b d) : Nonempty (Invocation s b) := by
  obtain ⟨r,p,res,g,t,tail,v,eq,read,hash,st,stack,verified⟩ := h.proof
  obtain ⟨_,_,u,us,w,ws,bound,gas,tag,rest,a,pr,ok,keep,ans⟩ := verified
  exact ⟨r,p,res,v,a,eq,read,⟨g,t,tail,hash,stack⟩,st,bound,
    ⟨u,w,gas,tag,rest,us,ws,pr,ok,keep⟩,ans⟩

def retirementHash (s : Sevm) (plan stamp epoch : Nat) :=
  let version := 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac
  let dom := Hk (be 32 version ++ be 32 (chainOf s) ++ be 32 (ownerOf s) ++ be 32 plan)
  let body := Hk (be 32 (cdw s 36) ++ be 32 epoch)
  Hk (be 32 dom ++ be 32 3 ++ be 32 (cdw s 4) ++ be 32 stamp ++ be 32 body)

def keyMaterial : Key → Nat
  | .reusable _ k | .wots _ k .. => k

/-- Canonical verify(address,bytes32,bytes32,bytes32,uint64,uint8,bytes).
Management uses a reusable key, index zero and height zero. -/
def adapterInput (p : Profile) (material digest : Nat) (sig : Bytes) :=
  toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters ++ be 32 material ++
    be 32 digest ++ be 32 0 ++ be 32 0 ++ be 32 224 ++ be 32 sig.length) ++ sig ++
    List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)

def modelHash (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) :=
  retirementHash s (c.plan m.ledger.current.base.era) (c.stamp m.ledger (actor s) g)
    (m.ledger.current.base.book (cdw s 36)).epoch

def keyProfile (s : Sevm) (b : Devm) (c : Codec) (k : Credential) :=
  profileOf c (words s b) (Agile.ident (scheme k.key))

def Invocation.target (x : Invocation s b) :=
  let key := (keyPtr x.row x.ptr).1.toB256
  (adapterAt x.after.memory (profileFree x.result.memory key).1.toB256).1.toB256.toAdr

def Invocation.input (x : Invocation s b) :=
  invocationBytes s x.result.memory (keyPtr x.row x.ptr).1.toB256 x.digest x.after

/-- These equalities concern memory, hashing and encoding only. No verdict. -/
structure Encoding (c : Codec) (m : Agile.State) (x : Invocation s b) (k : Credential) (g : Local.Group) : Prop where
  digest : x.digest.toNat = modelHash s c m g
  adapter : x.target = (Nat.toB256 (keyProfile s b c k).adapter).toAdr
  bytes : x.input = adapterInput (keyProfile s b c k) (keyMaterial k.key) x.digest.toNat (proofBytes s)

/-- External verifier soundness for the pinned profile on this call. -/
def AdapterSound (c : Codec) (m : Agile.State) (e : Agile.Env) (x : Invocation s b)
    (k : Credential) (g : Local.Group) : Prop :=
  let p := keyProfile s b c k
  ∀ sig : Bytes, sig.length ≤ 32768 →
  StaticAnswered s x.after (Nat.toB256 p.adapter).toAdr
    (adapterInput p (keyMaterial k.key) (modelHash s c m g) sig) (toU8 (be 32 1)) →
    e.verify k.key (.edit (domain s) m.ledger.current.base.era (request s m g))
      (sig.map UInt8.toNat) = true

theorem verifier_of_answer {x : Invocation s b} {k : Credential} {g : Local.Group}
    (codec : Encoding c m x k g) (sound : AdapterSound c m e x k g) :
    e.verify k.key (.edit (domain s) m.ledger.current.base.era (request s m g))
      ((proofBytes s).map UInt8.toNat) = true := by
  have yes : StaticAnswered s x.after x.target x.input (toU8 (be 32 1)) := x.answer
  rw [codec.adapter,codec.bytes,codec.digest] at yes
  apply sound (proofBytes s) _ yes
  rw [proofBytes,sliceD_length]
  exact x.bound

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation
#print axioms Blanc.Lift.FlatSafeOwner.verifier_of_answer
