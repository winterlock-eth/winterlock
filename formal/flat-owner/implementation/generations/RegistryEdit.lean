import FlatV.RegistryState

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

theorem Edit.registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector)
    (run : Exec 0 s b (.ok d)) (ctx : Edit.Context s b d c m e reads)
    (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Edit.Untouched s b)) :
    Registered s d (Agile.ident v) := by
  have adm := (ctx.frames r v read).admission
  rw [ctx.hash] at adm
  exact pre.keep away adm (Edit.edit_head image fresh fork sel ctx.sep run).frame

/-- The gate proves admission in the current era, so a nonzero era
activates the registration invariant for the actual inspected ID. -/
theorem Registered.inspection {i : Inspection s b r}
    (pre : Registered s b (idAt i.state i.ptr).toNat)
    (hash : c.slot = mapSlot) (eraNZ : era.read (words s b) ≠ 0) :
    profileHash (inspectedProfile c i) = (idAt i.state i.ptr).toNat := by
  rw [inspectedProfile,profileOf_evm _ hash]
  apply pre
  have adm := i.gate.admitted
  rw [sto_of_stor (congrFun i.same),sto_of_stor (congrFun i.same)] at adm
  simp only [era,Field.read,Nat.reduceMul,Nat.reducePow,Nat.div_one] at eraNZ
  exact adm.trans_ne eraNZ

theorem Registered.environment {i : Inspection s b r}
    (pre : Registered s b (idAt i.state i.ptr).toNat)
    (hash : c.slot = mapSlot) (eraNZ : era.read (words s b) ≠ 0)
    (digest : e.digest (profileDescriptor (inspectedProfile c i)) =
      descriptorHash (profileDescriptor (inspectedProfile c i)))
    (observe : ∀ v, (idAt i.state i.ptr).toNat = Agile.ident v →
      e.observe v = observeProfile i.state (inspectedProfile c i)) :
    ProfileEnvironment c e i :=
  ⟨pre.inspection hash eraNZ,digest,observe⟩

end Blanc.Lift.FlatSafeOwner
