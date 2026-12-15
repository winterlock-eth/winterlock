import FlatV.DigestProof

/-! Follow the original key allocation across the nested row lookup,
domain and statement hashes, and the verifier's scratch probes. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}

structure KeyRead (M : Mem) (p : B256) (id material h : Nat) : Prop where
  slot : profileSlot M p = mapSlot id 4
  key : (materialAt (keyMemory M p) p).1.toB256 = Nat.toB256 material
  height : (heightAt (keyMemory M p) p).1.toB256 = Nat.toB256 h
  next : ∃ f, (profileFree M p).1.toB256 = Nat.toB256 f ∧ Room (profileFree M p).2 f (192+abiSpace)

theorem key_read {M : Mem} {p id material h : Nat}
    (free : Space M (192+abiSpace)) (lo : 128 ≤ p) (hi : p+128 < 2^256)
    (bound : id < 2^256) (prof : mword M p = Nat.toB256 id)
    (key : mword M (p+32) = Nat.toB256 material)
    (height : mword M (p+128) = Nat.toB256 h) : KeyRead M (Nat.toB256 p) id material h := by
  obtain ⟨f,wf,fp,low,high⟩ := free
  unfold mword at prof key height
  constructor
  · rw [profileSlot,probe_slot]
    unfold heightAt materialAt keyMemory probe
    onorm
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,prof,toNat_toB256',
      Nat.mod_eq_of_lt bound]
  · unfold materialAt keyMemory probe
    onorm
    mem_simp
    exact key
  · unfold heightAt materialAt keyMemory probe
    onorm
    mem_simp
    exact height
  · unfold profileFree heightAt materialAt keyMemory probe
    refine ⟨f,?_,by mem_disch,?_,low,by omega⟩ <;> mem_simp <;> exact fp

theorem invocation_key {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    KeyRead x.result.memory (keyPtr x.row x.ptr).1.toB256 (Agile.ident (scheme k.key)) (keyMaterial k.key) 0 := by
  obtain ⟨f,ptr,frame⟩ := x.read.result fork call.signer
  have room := frame.fields.2.2
  rw [← ptr] at room
  obtain ⟨_,_,_,run,_⟩ := x.hash
  obtain ⟨_,space,keep⟩ := digest_bytes (n := 192+(abiSpace+managerSpace)) fork room call.signer call.group run
  have same : words s x.row = words s b := funext (sto_of_stor (congrFun x.same) s.currentTarget)
  rw [same] at frame
  have corr := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  simp only [rep.credential,row,Option.map_some] at corr
  have high := frame.room.high
  have low := frame.lo
  have base : (keyPtr x.row x.ptr).1.toB256 = Nat.toB256 (f+128) := by
    rw [ptr]
    unfold keyPtr
    rw [toNat_toB256',Nat.mod_eq_of_lt (by omega : f < 2^256)]
    exact frame.ptr
  rw [base]
  refine key_read (space.weaken (by omega)) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← corr.1]
    simp only [lookupData]
    split
    · split
      · exact sto_lt ..
      · exact (by decide : (0:Nat) < 2^256)
    · exact (by decide : (0:Nat) < 2^256)
  · rw [keep _ (by omega) (by omega),← corr.1]
    exact frame.id
  · rw [keep _ (by omega) (by omega),← corr.2.2.2.1]
    exact frame.material
  · rw [keep _ (by omega) (by omega),← corr.2.2.2.2 kind]
    exact frame.height

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation_key
