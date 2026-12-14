import FlatV.RetireCheck
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def materialAt (m : Mem) (key : B256) := m.read (key + Nat.toB256 32).toNat 32
def heightAt (m : Mem) (key : B256) :=
  (materialAt m key).2.read (key + Nat.toB256 128).toNat 32

/-- Each lookup reloads the id and overwrites both scratch words. -/
def probe (m : Mem) (key : B256) (base : Nat) :=
  let id := m.read key.toNat 32
  ((id.2.write 0 id.1.toB256.toBytes).write 32 (Nat.toB256 base).toBytes).read 0 64

theorem probe_slot (m : Mem) (key : B256) (base : Nat) :
    kec (probe m key base).1 = mapSlot (m.read key.toNat 32).1.toB256.toNat base := by
  rw [← scratch (m.read key.toNat 32).2, toB256_toNat]
  rfl

def Loaded (s : Sevm) (b : Devm) (m : Mem) (key digest idx ptr len : B256) :=
  let words := probe (heightAt m key).2 key 4
  let free := words.2.read 64 32
  let p := free.1.toB256
  ∃ u, u.getStor = b.getStor ∧ Checked s u (profileImage s b free.2 p (kec words.1)) p
    (materialAt m key).1.toB256 digest idx (heightAt m key).1.toB256 ptr len

theorem verifier_load {f n : Nat} (space : Room M f (192+(abiSpace+n))) {key digest idx ptr len : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (len :: ptr :: idx :: digest :: key :: tag :: S) M G)
      t_13ef_c20 (.done (.returned d))) : Loaded s b M key digest idx ptr len ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run
  ow at p
  okec at p
  ow at p
  obtain ⟨after,Y,_,hs,lenY,⟨gas,pr⟩,st,p⟩ := capture (k := 103) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial
      (.cons trivial (.cons trivial (.cons rfl .nil)))))))) p
  change Y.length = 1 at lenY
  obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp lenY
  ow at p
  obrto p with good
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm at pr
  obtain ⟨wf,fp,lo,hi⟩ := space
  obtain ⟨checked,g,left,le,keep⟩ := verifier_check (f := f+192) (n := n) (by
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
    onorm
    refine ⟨by mem_disch,?_,by omega,by omega⟩
    mem_simp) fork pr ⟨flag,_,st,good⟩
  refine ⟨⟨_,?_,checked⟩,g,left,by omega,?_⟩
  swap
  · intro i l u
    rw [St.memory,keep i l (by omega)]
    unfold mword
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
    onorm
    mem_simp
  funext a
  simp only [afterSload_getStor]

end Blanc.Lift.FlatSafeOwner
