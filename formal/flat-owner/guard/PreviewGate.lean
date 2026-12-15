import FlatV.PreviewHash
import FlatV.BoolReturn

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

def permissions (s : Sevm) (b : Devm) : Guard.Allow :=
  fun fact => decide (sto b s.currentTarget (mapSlot fact.val 0) % 256 ≠ 0)

def atWord (s : Sevm) (i : Nat) : Guard.Word := ⟨cdw s i,cdw_lt ..⟩

theorem permissions_load (key : B256) :
    permissions s (afterSload s b key) = permissions s b := by
  funext x
  simp only [permissions,sto_afterSload]

theorem returned {x a b1 c e : B256} (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (x :: a :: b1 :: c :: e :: tag :: S) M G)
      t_050c_c6 (.done (.returned d))) : x ≠ 0 := by
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ok.ne (S := S) rfl

theorem transaction (fork : CoveredFork s.benvStat.fork) (room : Room M 128 (128+n))
    (ok : Good d) (run : SFunc.Run prog s (St b (args s ++ tag :: S) M G)
      t_03ad_c19 (.returned d)) :
    let tx := Guard.fact 5 (cdw s 4)
    tx ≠ 0 ∧ permissions s b tx = true ∧
    ∃ b' m g, permissions s b' = permissions s b ∧ Room m 256 n ∧
      SFunc.RunCut prog s [] (St b' (Nat.toB256 0 :: (args s ++ tag :: S)) m g)
        t_03d9_c19 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  simp only [args,List.cons_append,List.nil_append] at p ⊢
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 42) (by decide) rfl p
  obtain ⟨m,_,rfl,left,nz⟩ := role_hash (r := 5) room a
  ow at p
  okec at p
  ow at p
  obr p with enabled
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  have wf := left.wf
  have free := left.free
  onorm at enabled p
  simp only [scratch,mask8] at enabled p
  refine ⟨fun eq => nz (congrArg Fin.val eq),decide_eq_true ?_,_,_,_,permissions_load _,
    ⟨by mem_disch,?_,left.low,left.high⟩,p⟩
  · change sto b s.currentTarget (mapSlot (Edit.factHash 5 (cdw s 4)) 0) % 256 ≠ 0
    omega
  · mem_simp
    exact free

/-- The entry proof, ABI return value and transaction permission apply to both caps. -/
theorem preview_transaction (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    cdw s 100 < 2^64 ∧ 132 + cdw s 100 ≤ s.data.length ∧
    Guard.fact 5 (cdw s 4) ≠ 0 ∧ permissions s b (Guard.fact 5 (cdw s 4)) = true ∧
    ∃ b' m g u, Good u ∧ permissions s b' = permissions s b ∧ Room m 256 (256*288) ∧
      SFunc.RunCut prog s [] (St b' (Nat.toB256 0 :: (args s ++ [Nat.toB256 182,Nat.toB256 selector])) m g)
        t_03d9_c19 (.done (.returned u)) := by
  obtain ⟨small,fits,_,_,body,p⟩ := preview_entry image fresh sel offset run
  have ok := bool_return p yes
  have start : Room (Mem.empty.write 64 (Nat.toB256 128).toBytes) 128 (128+256*288) :=
    ⟨Mem.wf_empty.write ..,by rw [read_write_word Mem.wf_empty,toB256_toU8_be],by decide,by decide⟩
  obtain ⟨nz,enabled,b',m,_,same,left,q⟩ := transaction fork start ok body
  exact ⟨small,fits,nz,enabled,b',m,_,_,ok,same,left,q⟩

end Blanc.Lift.FlatTransactionGuard
