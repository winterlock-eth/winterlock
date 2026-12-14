import FlatV.RowLookup
import FlatV.RetireReceipt

/-! Interpret the observed manager fields using the storage codec. Profile observation remains a separate law. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- Actual memory entering one compiled row read. -/
structure RowInput (s : Sevm) (out : Devm) (z : Nat) (p : B256) where
  mem : Mem
  frame : ∃ pre g t tail,
    SFunc.Run prog s (St pre (Nat.toB256 z :: t :: tail) mem g) t_0831_c74 (.returned out) ∧
    out.stack = p :: tail

theorem row_input {z : Nat} {p : B256} (h : RowRead s d (Nat.toB256 z) p) :
    Nonempty (RowInput s d z p) := by
  obtain ⟨pre,m,g,t,tail,run,st⟩ := h
  exact ⟨m,pre,g,t,tail,run,st⟩

def Allocated (m : Mem) (n : Nat) := ∃ f, Room m f (320+(320+(320+n)))

theorem RowInput.result {z n : Nat} {p : B256} (input : RowInput s d z p)
    (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128) (free : Allocated input.mem n) :
    ∃ f, p = Nat.toB256 f ∧ RowFrame d.memory f n (lookupData (words s d) z) := by
  obtain ⟨_,_,_,_,run,st⟩ := input.frame
  obtain ⟨_,room⟩ := free
  obtain ⟨same,f,ptr,h⟩ := rowLookup fork room hz run
  have eq := (List.cons.inj (st.symm.trans ptr)).1
  unfold words
  rw [show sto d s.currentTarget = _ from funext (sto_of_stor (congrFun same) s.currentTarget)]
  exact ⟨f,eq,h⟩

theorem RowFrame.fields {f n : Nat} {x : RowData} (h : RowFrame d.memory f n x) :
    (rightsAt d (Nat.toB256 f)).1.toB256 = Nat.toB256 x.rights ∧
    idAt d (Nat.toB256 f) = Nat.toB256 x.id ∧
    Room (keyPtr d (Nat.toB256 f)).2 (f+320) n := by
  have hi := h.room.high
  have ptr := h.ptr
  have bit := h.rights
  have prof := h.id
  unfold mword at ptr bit prof
  unfold idAt rightsAt keyPtr
  onorm
  simp only [ptr, read_snd,read_extend]
  onorm
  simp only [Nat.add_assoc,Nat.reduceAdd,bit,prof]
  exact ⟨trivial,trivial,⟨h.room.wf.extend _ _,h.room.free,h.room.low,h.room.high⟩⟩

theorem manage_bit (n : Nat) :
    Nat.toB256 1 &&& Nat.toB256 n ≠ 0 ↔ n.testBit 0 = true := by
  have mask (k : Nat) : 1 &&& k = k % 2 := by
    rw [Nat.and_comm]
    exact and_low_mask k 1
  rw [Nat.testBit_zero,decide_eq_true_eq]
  onorm
  rw [mask]
  omega

theorem row_corresponds {z : Nat} (hash : c.slot = mapSlot)
    (id : rowId r = z) (group : r.group = z / 2^64) :
    let w := words s b
    let x := lookupData w z
    match live c w r with
    | none => x = blank
    | some (k,stamp) => x.id = Agile.ident (scheme k.key) ∧ x.rights.testBit 0 = k.rights.manage ∧
        x.stamp = stamp ∧ x.material = keyMaterial k.key := by
  have word (i : Nat) : words s b i % 2^256 = words s b i := Nat.mod_eq_of_lt (sto_lt ..)
  simp only [live,credential,lookupData,rowHead,rowWords,groupWords,hash,rows,groups,headSlot,id,group,
    rowKey,rowEra,rowEpoch,rowStamp,headEpoch,era,Field.read,profile,height,material,rights,
    rowData,atOffset, Nat.div_one, Nat.mul_zero, Nat.pow_zero]
  have nested (w : Flat.Storage.Words) (i : Nat) (hi : i < 2^256) :
      atSlot w 0 i = w i := by simp only [atSlot,Nat.zero_add,Nat.mod_eq_of_lt hi]
  simp only [nested _ 0 (by decide),nested _ 1 (by decide),nested _ 2 (by decide),
    atOffset,Nat.reduceMul,Nat.add_zero,word]
  by_cases a : words s b 0 % 2^64 = words s b (mapSlot z 3 + 4) % 2^64
  · by_cases h : rowHead (words s b) z = words s b (mapSlot z 3 + 4) / 2^64 % 2^64
    · unfold rowHead headSlot at h
      simp only [a.symm,h,↓reduceIte,and_self]
      split <;> simp only [scheme,Agile.ident,keyMaterial,and_self]
    · unfold rowHead headSlot at h
      simp only [a.symm,h,Ne.symm h,↓reduceIte,and_false]
  · simp only [a,Ne.symm a,↓reduceIte,false_and]

def ProfileLaw (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop :=
  ∀ v, (idAt i.state i.ptr).toNat = Agile.ident v → Observed s i.state (Agile.ident v) →
    (profileOf c (words s b) (Agile.ident v)).oneTime = Agile.kind v →
    Agile.present e v = true

theorem read_law {i : Inspection s b r} (fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (hz : rowId r < 2^128) (hg : r.group = rowId r / 2^64)
    (input : RowInput s i.state (rowId r) i.ptr) (free : Allocated input.mem 0)
    (observe : ProfileLaw c e i) : ReadLaw c e i := by
  obtain ⟨f,ptr,frame⟩ := input.result fork hz free
  have same : words s i.state = words s b := funext (sto_of_stor (congrFun i.same) s.currentTarget)
  rw [same] at frame
  obtain ⟨bit,id,_⟩ := frame.fields
  have corr := row_corresponds (s := s) (b := b) hash rfl hg
  dsimp only at corr
  refine ⟨hash,?_,observe⟩
  dsimp only
  rw [ptr]
  cases h : live c (words s b) r with
  | none =>
    rw [h] at corr
    dsimp only
    rw [bit,corr]
    rfl
  | some pair =>
    obtain ⟨k,stamp⟩ := pair
    rw [h] at corr
    dsimp only
    obtain ⟨prof,rights,_,_⟩ := corr
    rw [bit,id,manage_bit,rights]
    have bound : (lookupData (words s b) (rowId r)).id < 2^256 := by
      simp only [lookupData]
      split
      · split
        · exact sto_lt ..
        · exact (by decide : (0:Nat) < 2^256)
      · exact (by decide : (0:Nat) < 2^256)
    exact ⟨Iff.rfl,by rw [toNat_toB256',Nat.mod_eq_of_lt bound,prof]⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.row_corresponds
#print axioms Blanc.Lift.FlatSafeOwner.read_law
