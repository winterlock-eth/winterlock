import FlatV.EditSurvivor
import FlatV.EditResult
import FlatV.EditCopy
import FlatV.EditRelay
import FlatV.EditLocate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Bytes from the last calldata copy through the row allocation. -/
def writeSpace := 192 + (128 + (576 + 160 + 192 + 96 + 192 + 128 + 160 + managerSpace))

theorem StoredFields.transport {post : Devm} {fields : Nat → Nat} {slot : Nat} (h : StoredFields s d slot fields)
    (same : post.getStor = d.getStor) : StoredFields s post slot fields := by
  have eq : row s post slot = row s d slot := by
    funext i
    exact sto_of_stor (congrFun same) _ _
  constructor <;> rw [eq]
  · exact h.id
  · exact h.material
  · exact h.account
  · exact h.first
  · exact h.depth
  · exact h.mask

theorem WrittenFields.transport {post : Devm} {fields : Nat → Nat} {slot stamp epoch : Nat}
    (h : WrittenFields s b d slot fields stamp epoch) (same : post.getStor = d.getStor) :
    WrittenFields s b post slot fields stamp epoch := by
  have eq : row s post slot = row s d slot := by
    funext i
    exact sto_of_stor (congrFun same) _ _
  refine ⟨h.key.transport same,?_,?_,?_,?_⟩
  · rw [eq,h.stamp]
  · rw [eq,h.era]
  · rw [eq,h.epoch]
  · intro j ne
    rw [sto_of_stor (congrFun same),h.other j ne]

theorem DatedFields.transport {post : Devm} {fields : Nat → Nat} {target stamp epoch oldRoot : Nat}
    (h : DatedFields s b d target fields stamp epoch oldRoot) (same : post.getStor = d.getStor) :
    DatedFields s b post target fields stamp epoch oldRoot := by
  obtain ⟨e,row,date⟩ := h
  refine ⟨e,row,?_,date.nonzero,?_⟩
  · rw [sto_of_stor (congrFun same),date.root]
  · intro j ne
    rw [sto_of_stor (congrFun same),date.other j ne]

theorem Applied.transport {post : Devm} (h : Applied s b d) (same : post.getStor = d.getStor) :
    Applied s b post := by
  obtain ⟨auth,acc,c,head,nz,write⟩ := h
  exact ⟨auth,acc,c,head,nz,write.transport same⟩

theorem Applied.stored (h : Applied s b d) (apart : Apart s) : Stored s d (mapSlot (cdw s 36) 3) 68 := by
  obtain ⟨_,_,_,_,_,write⟩ := h
  obtain ⟨z,w,date⟩ := write
  have eq (i : Nat) (hi : i < 5) : row s d (mapSlot (cdw s 36) 3) i = row s z (mapSlot (cdw s 36) 3) i :=
    date.other _ (apart i hi)
  obtain ⟨i,m,a,k,l,r⟩ := w.key
  constructor <;> simp only [Flat.Storage.Field.read, Flat.Storage.profile,Flat.Storage.material,
    Flat.Storage.scope,Flat.Storage.start,Flat.Storage.height,Flat.Storage.rights,
    eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)]
  · exact i
  · exact m
  · exact a
  · exact k
  · exact l
  · exact r

theorem transfer {y b1 c e f : B256} {i ptr : Nat} {initial : Devm} (fork : CoveredFork s.benvStat.fork)
    (signer : cdw s 4 < 2^128) (bound : cdw s 36 < 2^128) (hsur : cdw s 324 < 2^128) (room : Room M ptr writeSpace)
    (init : b.getStor = initial.getStor) (issuer : IssuerAt s initial M i ptr)
    (extra : keyWord s 68 128 = 0 → factHash 2 (keyWord s 68 0) ≠ 0)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (acceptance s) :: y :: Nat.toB256 i ::
        Nat.toB256 (cdw s 324) :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1030_c16 (.done (.returned d))) :
    Applied s initial d ∧ Manager s d (Nat.toB256 (cdw s 324)) ∧ Logged s initial d b.logs := by
  ow at p
  onorm at p
  obtain ⟨_,_,a1,p⟩ := call (k := 97) (by decide) rfl p
  obtain ⟨m,_,rfl,size,key⟩ := copy (n := 1632+managerSpace) room.free a1
  obtain ⟨fields,⟨wf,fp,lo,hi⟩,copied⟩ := key room
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  walk 1 at p
  onorm at p
  simp only [List.set,and128,Nat.mod_eq_of_lt signer,scratch] at p
  rw [sto_of_stor (congrFun init) s.currentTarget] at p
  have old := issuer.move copied (Nat.le_refl ptr)
  ow at p
  obtain ⟨low,high,atI,stamp,id⟩ := old
  unfold mword at atI stamp id
  onorm at p
  mem_simp at p
  simp only [atI,stamp] at p
  onorm at p
  mem_simp at p
  simp only [id,List.set] at p
  obtain ⟨_,d1,fact,p⟩ := call (k := 100) (by decide) rfl p
  have factLogs := silentCall (k := 100) (by decide) rfl fact
  have same1 := unchanged (k := 100) fork (by decide) rfl fact
  have grantRun := grant (f := ptr+192) (n := 1504+managerSpace) (run := fact)
  obtain ⟨free',keep,st,auth⟩ := grantRun ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
  rw [St.self st rfl] at p
  ow at p
  obtain ⟨_,after,a2,p⟩ := call (k := 101) (by decide) rfl p
  onorm at a2
  obtain ⟨Y,st100,len⟩ := a2.entry_stack_below _root_.id cert_check fork (k := 101) rfl rfl
    (List.take_append_drop 7 _).symm
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))))
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  rw [St.stack] at st100
  rw [St.self st100 rfl] at p
  walk 2 at p
  have kept : Keeps m d1.memory (ptr+192) := by
    intro i l u
    rw [keep _ l u]
    unfold mword
    mem_simp
  have moved := fields.transport kept room.low le_rfl
  obtain ⟨u,adv,nz,written,left,events⟩ :=
    relayLogged fork free' bound room.low (by omega) moved size a2
  have eq : sto d1 s.currentTarget = sto initial s.currentTarget :=
    by
      funext j
      rw [sto_of_stor (congrFun same1),sto_St,sto_afterSload,sto_of_stor (congrFun init)]
  rw [eq] at adv nz written events
  obtain ⟨same,finalLogs,manager⟩ := finishManager fork hsur left p
  refine ⟨⟨auth,extra,u,adv,nz,written.transport same⟩,manager,⟨u,adv,nz,written.transport same,?_⟩⟩
  rw [finalLogs,events,factLogs,afterSload_logs]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
