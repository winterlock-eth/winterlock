import FlatV.VerifierPayload
import FlatV.PresenceProfile

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s : Sevm} {b : Devm} {M : Mem} {ptr id material digest h : Nat} {p l : B256}

/-- The verifier takes its key from the supplied memory pointer and its
signature from the actual calldata slice. A successful child call reports
one true word. No assumption on the profile's verification algorithm. -/
theorem answer_at {idx : Nat} (fork : CoveredFork s.benvStat.fork) (index : idx < 2^64)
    (space : Space M (192+abiSpace)) (lo : 128 ≤ ptr) (hi : ptr+192 < 2^256)
    (bound : id < 2^256) (fits : h < 256)
    (prof : mword M ptr = Nat.toB256 id)
    (key : mword M (ptr+32) = Nat.toB256 material)
    (height : mword M (ptr+128) = Nat.toB256 h)
    (verified : Verified s b M (Nat.toB256 ptr) (Nat.toB256 digest) (Nat.toB256 idx) p l) :
    let profile := evmProfile s b id
    l.toNat ≤ 32768 ∧ ∃ after, after.getStor = b.getStor ∧ ProfileMatches after profile ∧
      StaticAnswered s after (Nat.toB256 profile.adapter).toAdr
        (adapterInputAt profile material digest idx h (s.data.sliceD p.toNat l.toNat 0)) (toU8 (be 32 1)) := by
  obtain ⟨_,_,u,us,v,vs,cap,gas,t,tail,a,pr,ok,keep,ans⟩ := verified
  have k := key_read space lo (by omega) bound prof key height
  let q := Nat.toB256 ptr
  change SFunc.Run prog s (St v ((profileFree M q).1.toB256 :: t :: tail)
    (profileImage s u (profileFree M q).2 (profileFree M q).1.toB256 (profileSlot M q)) gas)
      t_14bd_c101 (.returned a) at pr
  change StaticAnswered s a (adapterAt a.memory (profileFree M q).1.toB256).1.toB256.toAdr
    (payload s a.memory (profileFree M q).1.toB256 (materialAt (keyMemory M q) q).1.toB256
      (Nat.toB256 digest) (Nat.toB256 idx) (heightAt (keyMemory M q) q).1.toB256 p l)
    (toU8 (be 32 1)) at ans
  unfold q at pr ans
  obtain ⟨f,fp,room⟩ := k.next
  rw [k.slot,fp] at pr
  refine ⟨cap,a,keep.trans (vs.trans us),?_,?_⟩
  · have thin : Room _ f 192 := ⟨room.wf,room.free,room.low,by have := room.high; omega⟩
    obtain ⟨state,matched⟩ := evm_profile_run fork thin pr ok
    have same : evmProfile s u id = evmProfile s b id := by
      unfold evmProfile words
      rw [show sto u s.currentTarget = sto b s.currentTarget from
        funext (sto_of_stor (congrFun us) s.currentTarget)]
    rw [same] at matched
    exact matched.transport state.symm
  have profile := profile_read us room (presence_memory pr)
  obtain ⟨_,free⟩ := profile.free
  rw [fp,k.key,k.height,profile.target,payload_bytes free cap profile.dep profile.params
    profile.fits index fits] at ans
  have asWord : be 32 (Nat.toB256 digest).toNat = be 32 digest := by
    rw [toNat_toB256',show (2 : Nat)^256 = 256^32 by decide,be_mod]
  unfold adapterInputAt at ans
  rw [asWord] at ans
  exact ans

/-- Both profile probes read the signing key's id. The first uses only scratch
memory and therefore cannot change the id read by the second. -/
theorem enabled {s : Sevm} {b : Devm} {M : Mem} {ptr id : Nat} {digest idx p l : B256}
    (wf : Mem.Wf M) (lo : 128 ≤ ptr) (hi : ptr+192 < 2^256) (bound : id < 2^256)
    (prof : mword M ptr = Nat.toB256 id)
    (verified : Verified s b M (Nat.toB256 ptr) digest idx p l) : Gate s b id := by
  obtain ⟨admitted,unretired,_⟩ := verified
  unfold mword at prof
  rw [probe_slot] at admitted unretired
  unfold probe at unretired
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,toNat_toB256',
    Nat.mod_eq_of_lt (by omega : ptr < 2^256),prof,Nat.mod_eq_of_lt bound] at admitted unretired
  exact ⟨admitted,unretired⟩

end Blanc.Lift.FlatSafeOwner.Edit
