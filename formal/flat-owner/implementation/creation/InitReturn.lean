import FlatV.LogSilent
import Local.Interop
import FlatV.PresenceInstructions
import FlatV.EditPack

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}
  {a x y u v : B256}

private theorem packed (wf : Mem.Wf M) (x y z : B256) :
    ((((M.write (f+32) x.toBytes).write (f+42) y.toBytes).write (f+62) z.toBytes).read
      (f+32) 45).1 = x.toBytes.take 10 ++ (y.toBytes.take 20 ++ z.toBytes.take 15) := by
  have rd := Blanc.Lift.Mem.reads_data M
  have wf1 := wf.write (f+32) x.toBytes
  have wf2 := wf1.write (f+42) y.toBytes
  have rd' := ((rd.write wf (f+32) x.toBytes).write wf1 (f+42) y.toBytes).write wf2 (f+62) z.toBytes
  rw [rd'.read,show (45 : Nat) = 10 + (20 + 15) from rfl, slice_split,
    slice_write_before _ _ (by omega),slice_write_before _ _ (by omega),
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide),
    slice_split _ _ 20 15,show f+32+10=f+42 from rfl,
    slice_write_before _ _ (by omega),
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide),
    show f+42+20=f+62 from rfl, slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide)]

private theorem emitProxy (space : Space M 100)
    (p : SFunc.RunCut cert.prog s [] (St b (u :: v :: FlatProxy.implementation :: S) M G)
      t_021b_c9 (.done (.halted d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ d.output = FlatProxy.runtime.toList := by
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  ow at p
  obtain ⟨_,eq,out,stor,logs⟩ := ric_return p
  cases eq
  refine ⟨funext stor,logs,?_⟩
  onorm at out
  simp only [fp] at out
  onorm at out
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at out
  onorm at out
  have length : Nat.toB256 (2^256 + (2^256 + (77+f) - f) % 2^256 - 32) = Nat.toB256 45 := by
    rw [show 2^256 + (2^256 + (77+f) - f) % 2^256 - 32 = 2^256+45 by omega,← toB256_mod]
    rfl
  simp only [Nat.reducePow] at length
  simp (disch := mem_disch) only [length,read_write_disj,read_write_word,
    toB256_toU8_be,toNat_toB256',Nat.reducePow,Nat.reduceMod,read_extend] at out
  rw [out,packed (by mem_disch)]
  decide +kernel

private theorem hashGuard (wf : Mem.Wf M) (lo : 128 ≤ f) (hi : f + 15000 < 2^256)
    (p : SFunc.RunCut cert.prog s [] (St b (Nat.toB256 (f+14804) :: Nat.toB256 f ::
      u :: v :: FlatProxy.implementation :: S) M G) t_01d7_c9 (.done (.halted d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ d.output = FlatProxy.runtime.toList := by
  ow at p
  okec at p
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  have logs := Ninst.logs_of_logSilent_any (by decide) step
  obtain ⟨a,_,same,rfl⟩ := hash_step step
  ow at p
  obr p with ok
  clear ok
  onorm at p
  suffices done : d.getStor = a.getStor ∧ d.logs = a.logs ∧ d.output = FlatProxy.runtime.toList by
    refine ⟨done.1.trans ?_,done.2.1.trans logs,done.2.2⟩
    unfold Devm.getStor Devm.getAcct
    rw [same]
  refine emitProxy ?_ p
  have aligned : (Nat.toB256 (f+14804+31) &&& ~~~Nat.toB256 31) =
      Nat.toB256 ((f+14804+31)/32 * 32) := by
    rw [show (~~~Nat.toB256 31) = Nat.toB256 ((2^251-1)*2^5) by decide +kernel,
      and_eq,Nat.mod_eq_of_lt (by omega : f+14804+31 < 2^256),
      Nat.mod_eq_of_lt (by decide : (2^251-1)*2^5 < 2^256), and_mask]
    congr 1
    omega
  rw [aligned]
  refine ⟨(f+14804+31)/32 * 32,by mem_disch,?_,by omega,by omega⟩
  mem_simp

private theorem codeCopied {o : Outcome} {tag : B256}
    (hi : f + 15000 < 2^256)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 (32+f) :: tag :: S) M G)
      t_0a1a_c14 o) :
    ∃ gas bytes, o = .returned (St b (Nat.toB256 (f+14804) :: S) (M.write (32+f) bytes) gas) := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_codecopy step
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  injection eq with eq
  onorm at eq
  rw [show 14772+(32+f) = f+14804 by omega] at eq
  exact ⟨_,_,eq⟩

theorem proxy_return (space : Space M 15000)
    (p : SFunc.RunCut cert.prog s [] (St b (a :: x :: y :: u :: v :: FlatProxy.implementation :: S) M G)
      t_01c4_c9 (.done (.halted d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ d.output = FlatProxy.runtime.toList := by
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  ow at p
  onorm at p
  rw [fp,add_eq] at p
  obtain ⟨_,⟨_,run,p⟩ | ⟨_,run,_⟩⟩ :=
    ric_call (k := 14) (g := t_0a1a_c14) rfl p
  · obtain ⟨_,_,eq⟩ := codeCopied hi run
    injection eq with eq
    rw [eq] at p
    exact hashGuard (by mem_disch) lo hi p
  obtain ⟨_,_,eq⟩ := codeCopied hi run
  cases eq

end Blanc.Lift.Init.Member
