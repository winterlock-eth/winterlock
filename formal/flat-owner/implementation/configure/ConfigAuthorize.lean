import FlatV.ConfigArgs
import FlatV.ConfigDigest

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

theorem issuerFrame {i n : Nat} {m : Mem}
    (frame : RowFrame M i n (lookup s initial 4)) (keep : Keeps M m (i+320)) :
    KeyFrame m (i+128) (issuerKey s initial) := by
  have hi := frame.room.high
  have lo := frame.lo
  have bounds : (issuerKey s initial).id < 2^256 ∧ (issuerKey s initial).height < 256 := by
    simp only [issuerKey,lookup,lookupData]
    split_ifs
    · exact ⟨sto_lt ..,Nat.mod_lt _ (by decide)⟩
    all_goals exact ⟨by decide,by decide⟩
  exact ⟨by omega,by omega,bounds.1,bounds.2,(keep (i+128) (by omega) (by omega)).trans frame.id,
      (keep (i+160) (by omega) (by omega)).trans frame.material,(keep (i+256) (by omega) (by omega)).trans frame.height⟩

theorem authorize (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (space : Space M 90000) (hs : cdw s 4 < 2^128) (flag : cdw s 228 ≤ 1)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_0569_c85 (.done (.returned d))) :
    Approved s initial (issuerKey s initial) (configHash s (words s initial) id) 260 ∧
      ∃ u gas, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Space u.memory 50000 ∧
        SFunc.RunCut prog s [] (St u (Nat.toB256 id :: (args s ++ tag :: S)) u.memory gas)
          t_0589_c85 (.done (.returned d)) := by
  obtain ⟨f,room⟩ := space
  unfold args at p
  ow at p
  obtain ⟨_,u,row,p⟩ := call (k := 75) (by decide) rfl p
  obtain ⟨same,i,stack,frame,_,_⟩ := (rowLookup (n := 89040) fork room hs row).transport init
  rw [St.self stack rfl] at p
  obtain ⟨wf,fp,lo,hi⟩ := frame.room
  ow at p
  onorm at p
  have ptr := frame.ptr
  unfold mword at ptr
  rw [ptr] at p
  obtain ⟨_,v,stmt,p⟩ := call (k := 67) (by decide) rfl p
  have small := frame.lo
  obtain ⟨digest,free,keep,st⟩ := Config.digest (M := (u.memory.read i 32).2) (free := i+320) (u := 87504) fork
    ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩ hs flag stmt
  have store : sto u s.currentTarget = words s initial :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  rw [store] at digest
  rw [St.self digest rfl] at p
  ow at p
  onorm at p
  have preserved : Keeps u.memory v.memory (i+320) := by
    intro j low high
    rw [keep j low high]
    unfold mword
    mem_simp
  rw [show sto b s.currentTarget = sto initial s.currentTarget from
    funext (sto_of_stor (congrFun init) s.currentTarget)] at frame
  have key := issuerFrame (m := v.memory) (s := s) (initial := initial) frame preserved
  obtain ⟨yes,w,gas,kept,logs,room,p⟩ := approved (digest := configHash s (words s initial) id) (n := 50000) (field := 260) fork (st.trans same) key (free.weaken (by decide)) p
  have logRow := silentCall (k := 75) (by decide) rfl row
  have logStmt := silentCall (k := 67) (by decide) rfl stmt
  exact ⟨yes,w,gas,kept,logs.trans (logStmt.trans logRow),room,p⟩

end Blanc.Lift.FlatSafeOwner.Config
