import FlatV.ResetRoot
import FlatV.EditRelay
import FlatV.EditTransfer

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b d : Devm} {M : Mem} {free ptr G extra auth prior oldRoot : Nat}
  {tag plan : B256} {S : List B256}

def rootFields (s : Sevm) (j : Nat) :=
  if j = 0 then cdw s 100 else if j = 32 then cdw s 132 else if j = 160 then 3 else 0

def rootStamp (s : Sevm) (w v : Nat → Nat) (prior auth extra : Nat) :=
  let dest := cdw s 68
  bindHash prior (contextHash (domainWord s (v 1)) dest (installHash dest (rootFields s) w)
    (epochAt dest w) (countAt dest w)) auth extra

def registration (s : Sevm) (stamp prior ctx auth extra : Nat) :=
  [installedLog s (Nat.toB256 stamp) (Nat.toB256 prior) (Nat.toB256 ctx)
    (Nat.toB256 auth) (Nat.toB256 extra),
   writtenLog s (Nat.toB256 (cdw s 68)) (Nat.toB256 stamp) (toU8 (fieldBytes (rootFields s)))]

def Installed (s : Sevm) (d : Devm) (w : Nat → Nat) (prior auth extra oldRoot : Nat) (before : List Log) :=
  let dest := cdw s 68
  ∃ c, HeadUpdate dest (rootFields s) w (words s c) ∧ rootStamp s w (words s c) prior auth extra ≠ 0 ∧
    DatedFields s c d dest (rootFields s) (rootStamp s w (words s c) prior auth extra)
      (epochAt dest w) oldRoot ∧
    d.logs = before ++ registration s (rootStamp s w (words s c) prior auth extra) prior
      (contextHash (domainWord s (words s c 1)) dest (installHash dest (rootFields s) w)
        (epochAt dest w) (countAt dest w)) auth extra

/-- The ordinary edit and reset paths share the same group update,
registration, row writer and packed storage checks. -/
theorem install (fork : CoveredFork s.benvStat.fork) (size : cdw s 68 < 2^128)
    (room : Room M free (1504+managerSpace)) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ free)
    (root : RootAt s M ptr)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 ptr :: Nat.toB256 (cdw s 68) ::
      Nat.toB256 5523 :: Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
      plan :: tag :: S) M G) t_1adf_c149 (.done (.returned d))) :
    Installed s d (words s b) prior auth extra oldRoot b.logs ∧ Space d.memory managerSpace := by
  have key : MemoryKey M ptr (rootFields s) :=
    ⟨root.key.id,root.key.material,root.scope,root.start,root.key.height,root.rights⟩
  have fits : Widths (rootFields s) := by
    constructor <;> simp [rootFields]
  have bounds : ∀ j, rootFields s j < 2^256 := by
    intro j
    unfold rootFields
    split_ifs <;> first | exact cdw_lt .. | decide
  ow at p
  obtain ⟨_,after,a,p⟩ := call (k := 101) (by decide) rfl p
  obtain ⟨Y,st100,len⟩ := a.entry_stack_below _root_.id cert_check fork (k := 101) rfl rfl
    (List.take_append_drop 7 _).symm
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))))
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  rw [St.stack] at st100
  rw [St.self st100 rfl] at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  obtain ⟨c,m,_,adv,logs,rem,keep,head,writer⟩ := relayPrefix fork room size lo outside key fits a
  obtain ⟨nz,written,left,events⟩ := registrationLogs fork rem size (by omega) (by omega) head
    (by unfold epochAt; omega) (by rw [← adv.count]; omega) lo (by omega)
    (key.transport keep lo outside) fits bounds writer
  rw [logs] at events
  exact ⟨⟨c,adv,nz,written.transport rfl,events⟩,left⟩

end Blanc.Lift.FlatSafeOwner.Reset
