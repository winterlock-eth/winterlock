import OwnerEvm.SafeHash
import FlatV.SignDefs

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def safeDomain (s : Sevm) := Hk (be 32 DOMAIN_TYPEHASH ++ be 32 (chainOf s) ++ be 32 (account s))

def envelopeHash (s : Sevm) (message : Bool) :=
  if message then safeMessageHash (chainOf s) (account s) (cdw s (pos s+64))
  else safeTxHash (chainOf s) (account s) ((s.data.sliceD (pos s+64) 288 0).map UInt8.toNat) (nonce s)

theorem account_lt (s : Sevm) : account s < 2^160 := by
  have addr (a : Adr) : a.toNat < 2^160 := by
    rw [← toAdr_toNat a,Nat.toNat_toAdr,Nat.lo]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  simpa [account,Adr.toB256,Adr.toNat,B256.toNat,B128.toNat] using addr s.caller

theorem domain {z ptr flag : B256} (room : Room M 128 610)
    (run : SFunc.Run prog s (St b (z :: ptr :: flag :: Nat.toB256 (account s) :: tag :: S) M G)
      t_2436_c146 (.returned d)) :
    ∃ m gas, Room m 256 482 ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 9478 :: flag :: Nat.toB256 0 :: Nat.toB256 (safeDomain s) ::
        Nat.toB256 0 :: z :: ptr :: flag :: Nat.toB256 (account s) :: tag :: S) m gas)
          (t_24aa_c146.branch t_2506_c146) (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  mem_simp at p
  have account160 := account_lt s
  have account256 : account s < 2^256 := by omega
  simp only [Nat.reducePow] at account160 account256
  simp only [List.set,toNat_toB256',Nat.reducePow,Nat.reduceMod,
    Nat.mod_eq_of_lt account256,Nat.mod_eq_of_lt account160] at p
  mem_simp at p
  simp only [← toU8_append,kec_toU8,← List.append_assoc] at p
  refine ⟨_,_,⟨by mem_disch,?_,by decide,by decide⟩,p⟩
  mem_simp

private theorem length66 (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (f + 98) - f) % 2^256 - 32) = Nat.toB256 66 := by
  rw [show 2^256 + (2^256 + (f + 98) - f) % 2^256 - 32 = 2^256 + 66 by omega, ← toB256_mod]
  rfl

private theorem read1901 (wf : Mem.Wf M) (i : Nat) :
    ((M.write i (Nat.toB256
      11309588061646438093662687302255421419811724423900836950936401294474059186176).toBytes).read i 2).1 =
      toU8 (be 2 0x1901) := by
  rw [read_write wf,slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide)]
  decide +kernel

private theorem finalHash {f n : Nat} {t v u z ptr flag caller : B256}
    (room : Room M f (98+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 98 :: Nat.toB256 f :: t :: v ::
        u :: z :: ptr :: flag :: caller :: tag :: S) M G) (tailAt 24 t_2567_c43) (.done (.returned d))) :
    ∃ m gas, d = St b (Nat.toB256 (kec (M.read (f+32) 66).1) :: S) m gas ∧
      Room m (f+98) n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  ow at p
  obtain ⟨_,last⟩ := ric_ret p
  onorm at last
  simp only [List.set,fp] at last
  onorm at last
  have len := length66 f
  simp only [Nat.reducePow] at len
  simp only [len,Nat.add_comm 32 f,Nat.add_comm 98 f] at last
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at last
  cases last
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩⟩
  mem_simp

theorem hash712 {body dom f n : Nat} {t u z ptr flag caller : B256}
    (room : Room M f (98+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 body :: t :: Nat.toB256 dom ::
        u :: z :: ptr :: flag :: caller :: tag :: S) M G) t_2567_c43 (.done (.returned d))) :
    ∃ m gas, d = St b (Nat.toB256 (Hk (be 2 6401 ++ be 32 dom ++ be 32 body)) :: S) m gas ∧
      Room m (f+98) n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  walk 24 at p
  onorm at p
  simp only [fp,List.set] at p
  onorm at p
  have res := finalHash (f := f) (n := n) (p := p) ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
  simp (disch := mem_disch) only [read_write_word,read_write_disj,read_66,read1901,
    Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at res
  exact res

end Blanc.Lift.FlatSafeOwner.Sign
