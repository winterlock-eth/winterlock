import FlatV.PreviewHash
import FlatV.BoolReturn

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Inputs of the internal preview. The external ABI and the rowAt
continuation supply different offsets and allocator positions. -/
structure Input where
  size : Nat
  base : Nat
  stamp : Guard.Word
  profile : Guard.Word

def inputs (cfg : Input) := [Nat.toB256 cfg.size,Nat.toB256 cfg.base,
  Nat.toB256 cfg.stamp.val,Nat.toB256 cfg.profile.val]

variable {s : Sevm} {cfg : Input} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

def permissions (s : Sevm) (b : Devm) : Guard.Allow :=
  fun fact => decide (sto b s.currentTarget (mapSlot fact.val 0) % 256 ≠ 0)

def atWord (s : Sevm) (i : Nat) : Guard.Word := ⟨cdw s i,cdw_lt ..⟩

theorem samePermissions (s : Sevm) (same : d.getStor = b.getStor) :
    permissions s d = permissions s b := by
  funext fact
  change decide (((d.getStor s.currentTarget).get (Nat.toB256 (mapSlot fact.val 0))).toNat % 256 ≠ 0) = _
  rw [same]
  rfl

theorem sameState (s : Sevm) (same : d.state = b.state) :
    permissions s d = permissions s b := by
  apply samePermissions
  funext addr
  simp only [Devm.getStor,Devm.getAcct,same]

theorem loadState (key : B256) :
    (afterSload s b key).state = b.state := by
  unfold afterSload
  split <;> rfl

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

theorem transaction (fork : CoveredFork s.benvStat.fork) (room : Room M f (128+n))
    (ok : Good d) (run : SFunc.Run prog s (St b (inputs cfg ++ tag :: S) M G)
      t_03ad_c19 (.returned d)) :
    let tx := Guard.fact 5 cfg.profile.val
    tx ≠ 0 ∧ permissions s b tx = true ∧
    ∃ (b' : Devm) (m : Mem) (g : Nat), b'.state = b.state ∧ Room m (f+128) n ∧
      SFunc.RunCut prog s [] (St b' (Nat.toB256 0 :: (inputs cfg ++ tag :: S)) m g)
        t_03d9_c19 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  simp only [inputs,List.cons_append,List.nil_append] at p ⊢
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
  have low := left.low
  have high := left.high
  have free := left.free
  onorm at enabled p
  simp only [scratch,mask8] at enabled p
  refine ⟨fun eq => nz (congrArg Fin.val eq),decide_eq_true ?_,_,_,_,loadState _,
    ⟨by mem_disch,?_,left.low,left.high⟩,p⟩
  · change sto b s.currentTarget (mapSlot (Edit.factHash 5 cfg.profile.val) 0) % 256 ≠ 0
    omega
  · mem_simp
    exact free


def workspace := 128 + 256*288

/-- On approval the same permissions are available for the next vote.
The free pointer can advance by the transaction fact plus 256 links. -/
def Internal (cap : Nat) :=
  ∀ {s : Sevm} {b d : Devm} {cfg : Input} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256},
    CoveredFork s.benvStat.fork → cfg.size < 2^64 → cfg.base < 2^68 → cfg.base+cfg.size ≤ s.data.length →
    Room M f (workspace+n) → Good d →
    SFunc.Run prog s (St b (inputs cfg ++ tag :: S) M G) t_03ad_c19 (.returned d) →
    Guard.preview (permissions s b) cap cfg.profile cfg.stamp (s.data.sliceD cfg.base cfg.size 0) = some true ∧
    d.state = b.state ∧ ∃ j, Room d.memory j n

theorem preview_abi {cap : Nat} (internal : Internal cap) (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    Guard.preview (permissions s b) cap (atWord s 4) (atWord s 36)
      (s.data.sliceD 132 (cdw s 100) 0) = some true := by
  obtain ⟨small,fits,_,_,body,p⟩ := preview_entry image fresh sel offset run
  have ok := bool_return p yes
  have start : Room (Mem.empty.write 64 (Nat.toB256 128).toBytes) 128 (workspace+0) :=
    ⟨Mem.wf_empty.write ..,by rw [read_write_word Mem.wf_empty,toB256_toU8_be],by decide,by decide⟩
  exact (internal (cfg:=⟨cdw s 100,132,atWord s 36,atWord s 4⟩)
    fork small (by decide : (132:Nat) < 2^68) fits start ok body).1

end Blanc.Lift.FlatTransactionGuard
