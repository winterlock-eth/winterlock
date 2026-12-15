import FlatV.ResetFront
import FlatV.ConfigAuthorize

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G i : Nat} {tag : B256} {S : List B256}

def Power (s : Sevm) (b : Devm) :=
  (lookup s b 4).rights = 32 ∨ Manager s b (Nat.toB256 (cdw s 4))

def Loaded (s : Sevm) (b : Devm) (M : Mem) (i : Nat) :=
  ∃ free, Room M free 190000 ∧ IssuerAt s b M i free ∧ KeyFrame M (i+128) (issuerKey s b)

theorem Loaded.transport (h : Loaded s b M i) (same : d.getStor = b.getStor) :
    Loaded s d M i := by
  obtain ⟨free,room,⟨lo,hi,ptr,stamp,id⟩,key⟩ := h
  have eq : lookup s d 4 = lookup s b 4 := by
    unfold lookup
    rw [funext (sto_of_stor (congrFun same) s.currentTarget)]
  refine ⟨free,room,⟨lo,hi,ptr,?_,?_⟩,?_⟩
  · rw [eq]; exact stamp
  · rw [issuerKey,eq]; exact id
  · unfold issuerKey
    rw [eq]
    exact key

theorem issuer (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (space : Space M 200000)
    (run : SFunc.Run prog s (St b (args s ++ tag :: S) M G) t_0aad_c71 (.returned d)) :
    Power s b ∧ ∃ u i m gas, u.getStor = b.getStor ∧ u.logs = b.logs ∧ Loaded s u m i ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 i :: (args s ++ tag :: S)) m gas)
        t_0ad3_c71 (.done (.returned d)) := by
  obtain ⟨_,room⟩ := space
  have p := run.cut
  unfold args at p
  ow at p
  obtain ⟨_,u,row,p⟩ := call (k := 75) (by decide) rfl p
  obtain ⟨st,i,stack,frame,_,_⟩ := rowLookup (n := 199040) fork room hs row
  have logs := silentCall (k := 75) (by decide) rfl row
  have lo := frame.lo
  obtain ⟨wf,fp,low,hi⟩ := frame.room
  rw [St.self stack rfl] at p
  ow at p
  onorm at p
  have ptr := frame.ptr
  have rights := frame.rights
  unfold mword at ptr rights
  rw [ptr] at p
  onorm at p
  mem_simp at p
  have source : IssuerAt s b u.memory i (i+320) :=
    ⟨lo,by omega,frame.ptr,frame.stamp,frame.id⟩
  have key := Config.issuerFrame (s := s) (initial := b) frame
    (show Keeps u.memory u.memory (i+320) from fun _ _ _ => rfl)
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨eq,_,p⟩
  · ow at p
    obtain ⟨v,Y,_,same,len,⟨_,check⟩,p⟩ := skip (k := 90) fork (by decide) (by decide) rfl rfl
      (by exact .cons trivial (.cons rfl .nil)) p
    change Y.length = 0 at len
    obtain rfl := List.length_eq_zero_iff.mp len
    have go := manager_frame (f := i+320) (n := 197888) hs (fork := fork) (run := check)
    obtain ⟨mgr,g,left,advance,keep⟩ := go ⟨by mem_disch,fp,low,hi⟩
    have kept : Keeps u.memory v.memory (i+320) := keep
    refine ⟨.inr (mgr.transport st.symm),v,i,_,_,same.trans st,
      (silentCall (k := 90) (by decide) rfl check).trans logs,Loaded.transport ?_ (same.trans st),p⟩
    exact ⟨g,⟨left.wf,left.free,left.low,by have := left.high; omega⟩,
      source.move kept advance,key.transport kept (by omega)⟩
  have recovery : (lookup s b 4).rights = 32 := by
    onorm at eq
    rw [show 160+(i+128) = i+288 by omega,rights] at eq
    onorm at eq
    have fits : (lookup s b 4).rights < 256 := by
      simp only [lookup,lookupData]
      split_ifs
      · exact Nat.mod_lt _ (by decide)
      all_goals decide
    unfold lookup at fits ⊢
    rw [Nat.and_comm,and_8] at eq
    omega
  refine ⟨.inl recovery,u,i,_,_,st,logs,Loaded.transport ?_ st,p⟩
  exact ⟨i+320,⟨by mem_disch,fp,low,by omega⟩,source.move (fun _ _ _ => rfl) le_rfl,
    key.transport (f := i+320) (fun _ _ _ => rfl) (by omega)⟩

end Blanc.Lift.FlatSafeOwner.Reset
