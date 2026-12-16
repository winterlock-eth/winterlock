import FlatV.ConfigEnableWrite

/-! `configure` up to its branch on `enable`: dispatch, the checks before the verifier
call, and `_verify` itself. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm}

/-- What the compiled checks before the write establish. The ABI bounds, the issuer's
manager check, the signed deadline, the target not retired, the proof slice bounds, and
`_verify`'s acceptance of the configure digest (index 0) for the issuer's key. -/
structure Authorized (s : Sevm) (b : Devm) : Prop where
  signer : cdw s 4 < 2^128
  flag : cdw s 228 < 2
  offset : cdw s 260 < 2^64
  survivor : cdw s 292 < 2^128
  adapter : cdw s 36 < 2^160
  dependency : cdw s 100 < 2^160
  oneTime : cdw s 196 < 2
  manager : Manager s b (Nat.toB256 (cdw s 4))
  current : s.benvStat.time.toNat ≤ configDeadline s
  deadline : configDeadline s < 2^64
  unretired : sto b s.currentTarget (mapSlot (targetId s) 5) / 2^64 % 256 = 0
  span : s.data.length < 2^256 → (configPtr s).toNat + (configLen s).toNat < 2^256
  proof : ∃ (row : Devm) (memory : Mem) (ptr : Nat), row.state = b.state ∧
    (∃ x f, RowAt memory 128 f x ptr (rowView s b (cdw s 4))) ∧
    VerifiedAt s row memory ptr (configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s)) 0
      (configPtr s) (configLen s)

/-- The state at the branch on `enable`: the verifier call kept storage and every
account's code that was not empty. -/
def Pending (s : Sevm) (b d : Devm) : Prop :=
  ∃ a m g f t rest raw, a.getStor = b.getStor ∧
    (∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) ∧
    a.logs = b.logs ∧ d.state = raw.state ∧ d.logs = raw.logs ∧
    Room m f (192 + (192 + (managerSpace + (32 + 0)))) ∧
    SFunc.RunCut prog s [] (St a (Nat.toB256 (targetId s) :: Nat.toB256 (cdw s 292) ::
      Nat.toB256 (configSigned s) :: Nat.toB256 (cdw s 228) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
      t :: rest) m g) t_0527_c107 (.done (.returned raw))

theorem path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : Authorized s b ∧ Pending s b d := by
  obtain ⟨b',g,M,t,rest,raw,left,right,llog,rlog,h1,h2,h3,h4,room,main⟩ := dispatch image fresh fork sel run
  have high : 128 + (managerSpace + (32768 + (verifySpace + (192 + (192 + (managerSpace + (32 + 0))))))) < 2^256 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by unfold managerSpace verifySpace abiSpace entrySpace; omega) 128)
      room.high
  obtain ⟨mgr,now,dl,flag,ad,dep,unretired,span,a,m,g1,x,y,f1,f2,sa,la,at1,l12,r2,p⟩ :=
    authorize (n := verifySpace + (192 + (192 + (managerSpace + (32 + 0))))) fork ⟨room.wf,room.free,room.low,high⟩ h1 h2
      main
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 122) (by decide) rfl p
  have log2 := cfgSilent (k := 122) (by decide) rfl e
  obtain ⟨ver,a2,m2,g2,fe,st2,code2,rfl,r3,_,_⟩ := verifyAtRun fork at1.qlo (at1.qhi.trans l12) r2 e
  clear e
  have s2 : a2.getStor = b.getStor := st2.trans (fromState (sa.trans left))
  rw [rowView_state left] at at1
  rw [configDigestWord_state left] at ver
  rw [sto_state left] at unretired
  refine ⟨⟨h1,h2,h3,h4,ad,dep,flag,(Manager.state left _).mp mgr,now,dl,unretired,span,
      ⟨a,m,y,sa.trans left,⟨x,f1,at1⟩,ver⟩⟩,
    a2,m2,_,fe,t,rest,raw,s2,?_,?_,right,rlog,r3,p⟩
  · intro z hz
    have ea := getCode_of_state (sa.trans left) z
    rw [code2 z (by rwa [ea]), ea]
  · have l2 : a2.logs = a.logs := log2
    rw [l2, la, llog]

end Blanc.Lift.FlatSafeOwner.Config
