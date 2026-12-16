import FlatV.RetireCheck
import FlatV.ProfileMemory
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def materialAt (m : Mem) (key : B256) := m.read (key + Nat.toB256 32).toNat 32
def heightAt (m : Mem) (key : B256) :=
  (materialAt m key).2.read (key + Nat.toB256 128).toNat 32

/-- A mapping lookup with the ID already on the stack: both scratch words, then the hash input. -/
def probeId (m : Mem) (id : B256) (base : Nat) :=
  ((m.write 0 id.toBytes).write 32 (Nat.toB256 base).toBytes).read 0 64

theorem probeId_slot (m : Mem) (id : B256) (base : Nat) :
    kec (probeId m id base).1 = mapSlot id.toNat base := by
  rw [← scratch m, toB256_toNat]
  rfl

/-- The configured profile `profiles[id]`, loaded into a fresh six-word allocation at `p`
(the compiled sequence of `_verify`, as in the old runtime). -/
def loadImage (s : Sevm) (b : Devm) (m : Mem) (p : B256) (k : Nat) :=
  let w := sto b s.currentTarget
  let mask := 2^160-1
  let m := m.write 64 (p + Nat.toB256 192).toBytes
  let m := m.write p.toNat (Nat.toB256 (mask &&& w k)).toBytes
  let m := m.write (p + Nat.toB256 32).toNat (Nat.toB256 (w (k+1))).toBytes
  let m := m.write (p + Nat.toB256 64).toNat (Nat.toB256 (mask &&& w (k+2))).toBytes
  let m := m.write (p + Nat.toB256 96).toNat (Nat.toB256 (w (k+3))).toBytes
  let m := m.write (p + Nat.toB256 128).toNat (Nat.toB256 (w (k+4))).toBytes
  m.write (p + Nat.toB256 160).toNat (Nat.toB256 (if ¬(255 &&& w (k+5)) % 2^256 = 0 then 1 else 0)).toBytes

/-- The configured branch of `_verify`: key material and height read from the key,
the stored profile loaded, then `Profiles.check` succeeded. -/
def Loaded (s : Sevm) (b : Devm) (m : Mem) (id key digest idx ptr len : B256) :=
  let words := probeId (heightAt m key).2 id 4
  let free := words.2.read 64 32
  let p := free.1.toB256
  ProfileAt (loadImage s b free.2 p (kec words.1)) p.toNat (tableAt (sto b s.currentTarget) (kec words.1)) ∧
  ∃ u, u.getStor = b.getStor ∧ Checked s u (loadImage s b free.2 p (kec words.1)) p
    (materialAt m key).1.toB256 digest idx (heightAt m key).1.toB256 ptr len

/-- The six words `_verify` copies from `profiles[id]` form the table profile at `p`. -/
theorem loadImage_at {m : Mem} {p : B256} {k : Nat} (wf : Mem.Wf m) (lo : 128 ≤ p.toNat)
    (hi : p.toNat + 192 < 2^256) :
    ProfileAt (loadImage s b m p k) p.toNat (tableAt (sto b s.currentTarget) k) := by
  have add (j : Nat) (h : j ≤ 192) : (p + Nat.toB256 j).toNat = p.toNat + j := by
    conv_lhs => rw [← toB256_toNat p]
    rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have m160 (x : Nat) : Nat.toB256 ((2^160-1) &&& x) = Nat.toB256 (x % 2^160) := by
    rw [Nat.land_comm, and_low_mask]
  have m8 (x : Nat) : (255 &&& x) % 2^256 = x % 256 := by
    rw [mask8, Nat.mod_eq_of_lt (by omega)]
  refine ⟨lo,hi,?_,?_,?_,?_,?_,?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  all_goals
    unfold loadImage mword tableAt
    dsimp only
    simp only [add 32 (by decide), add 64 (by decide), add 96 (by decide), add 128 (by decide),
      add 160 (by decide)]
    mem_simp
  all_goals try simp only [m160]
  congr 1
  rw [m8]
  by_cases h : sto b s.currentTarget (k + 5) % 256 = 0 <;> simp [h]

theorem getCode_afterSload (s : Sevm) (b : Devm) (k : B256) (x : Adr) :
    (afterSload s b k).getCode x = b.getCode x :=
  getCode_of_state (loadState s b k) x

theorem verifier_load {f n : Nat} (space : Room M f (192+(abiSpace+n))) {v code id key digest idx ptr len : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (v :: code :: id :: len :: ptr :: idx :: digest :: key :: tag :: S) M G)
      t_17ac_c30 (.done (.returned d))) : Loaded s b M id key digest idx ptr len ∧
      d.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run
  ow at p
  okec at p
  ow at p
  obtain ⟨after,Y,_,hs,lenY,⟨gas,pr⟩,st,p⟩ := capture (k := 139) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial
      (.cons trivial (.cons trivial (.cons rfl .nil)))))))) p
  change Y.length = 1 at lenY
  obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp lenY
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obr p with good
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm at pr
  obtain ⟨wf,fp,lo,hi⟩ := space
  have pf : ((probeId (heightAt M key).2 id 4).2.read 64 32).1.toB256 = Nat.toB256 f := by
    unfold probeId heightAt materialAt
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
  have pn : (((probeId (heightAt M key).2 id 4).2.read 64 32).1.toB256).toNat = f := by
    rw [pf, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have at_ := loadImage_at (s := s) (b := b) (k := kec (probeId (heightAt M key).2 id 4).1)
    (m := ((probeId (heightAt M key).2 id 4).2.read 64 32).2)
    (by unfold probeId heightAt materialAt; mem_disch) (by rw [pn]; omega)
    (by rw [pn]; unfold abiSpace at hi; omega)
  obtain ⟨checked,stor,codes,g,left,le,keep⟩ := verifier_check (f := f+192) (n := n) (by
    unfold loadImage probeId heightAt materialAt
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
    onorm
    refine ⟨by mem_disch,?_,by omega,by omega⟩
    mem_simp) fork (toB256_toNat _).symm at_ pr ⟨flag,_,st,good⟩
  refine ⟨⟨at_,_,?_,checked⟩,stor.trans (by funext a; simp only [afterSload_getStor]),fun x hx => ?_,
    g,left,by omega,?_⟩
  rotate_left
  · exact (codes x (by simp only [getCode_afterSload]; exact hx)).trans (by simp only [getCode_afterSload])
  · intro i l u
    rw [St.memory,keep i l (by omega)]
    unfold mword loadImage probeId heightAt materialAt
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
    onorm
    mem_simp
  funext a
  simp only [afterSload_getStor]

end Blanc.Lift.FlatSafeOwner
