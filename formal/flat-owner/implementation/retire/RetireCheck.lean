import FlatV.AbiMemory
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def adapterAt (m : Mem) (profile : B256) := m.read profile.toNat 32
def depAt (m : Mem) (profile : B256) :=
  (adapterAt m profile).2.read (profile + Nat.toB256 64).toNat 32
def paramsAt (m : Mem) (profile : B256) :=
  (depAt m profile).2.read (profile + Nat.toB256 128).toNat 32

def payload (s : Sevm) (m : Mem) (profile key digest idx height ptr len : B256) :=
  let free := (paramsAt m profile).2.read 64 32
  let start := Nat.toB256 36 + free.1.toB256
  wire (encodeArgs s free.2 start (depAt m profile).1.toB256 (paramsAt m profile).1.toB256
    key digest idx height ptr len) (endOfArgs start len)

def Checked (s : Sevm) (b : Devm) (m : Mem) (profile key digest idx height ptr len : B256) : Prop :=
  len.toNat ≤ 32768 ∧ ∃ g t tail after,
    SFunc.Run prog s (St b (profile :: t :: tail) m g) t_14bd_c101 (.returned after) ∧
    Good after ∧ after.getStor = b.getStor ∧
    StaticAnswered s after (adapterAt after.memory profile).1.toB256.toAdr
      (payload s after.memory profile key digest idx height ptr len) (toU8 (be 32 1))

theorem verifier_check {n : Nat} (space : Space M (abiSpace+n)) {profile key digest idx height ptr len : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (len :: ptr :: height :: idx :: digest :: key :: profile :: tag :: S) M G)
      t_227b_c103 (.returned d)) (ok : Good d) : Checked s b M profile key digest idx height ptr len ∧ Space d.memory n := by
  have p := run.cut
  ow at p
  obrto p with cap
  · ow at p
    obtain ⟨after,Y,_,hs,lenY,⟨gas,pr⟩,st,p⟩ := capture (k := 101) fork (by decide) rfl rfl
      (by exact .cons trivial (.cons rfl .nil)) p
    change Y.length = 1 at lenY
    obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp lenY
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨present,_,p⟩
    · ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,eq⟩ := ric_ret p
      cases eq
      exact (ok.ne (St.stack ..) rfl).elim
    ow at p
    obtain ⟨g,u,enc,p⟩ := enter (k := 107) (by decide) rfl p
    obtain ⟨_,rfl⟩ := encoded enc
    have answer := verifier_answer fork p ok
    have bound : len.toNat ≤ 32768 := by
      have h := B256.toNat_lt len
      rw [← toB256_toNat len] at cap
      onorm at cap
      omega
    onorm at answer
    refine ⟨⟨bound,_,_,_,_,pr,⟨flag,_,st,eqCheck_eq_zero (eqCheck_ne_zero present)⟩,hs,answer.1⟩,?_⟩
    obtain ⟨f,room⟩ := space
    obtain ⟨wf,fp,lo,hi⟩ := keptRoom (presence_memory pr) room
    simp only [read_snd,read_extend,fp,add_eq,Nat.add_comm 36 f] at answer
    apply answer.2
    refine image_room ?_ bound
    refine args_room ?_ bound
    refine ⟨by mem_disch,?_,lo,hi⟩
    simp only [read_extend,fp]
  · ow at p
    rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
    · ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨_,eq⟩ := ric_ret p
      cases eq
      exact (ok.ne (St.stack ..) rfl).elim
    exact (cap (eqCheck_ne_zero bad)).elim

end Blanc.Lift.FlatSafeOwner
