import FlatV.AbiMemory
import FlatV.PresenceCheck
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
  len.toNat ≤ 32768 ∧ (∃ f, Room m f abiSpace) ∧ ∃ g t tail after,
    SFunc.Run prog s (St b (profile :: t :: tail) m g) t_3464_c194 (.returned after) ∧
    Good after ∧ after.state = b.state ∧
    StaticAnswered s after (adapterAt after.memory profile).1.toB256.toAdr
      (payload s after.memory profile key digest idx height ptr len) (toU8 (be 32 1))

private theorem verifier_memory {m : Mem} {f n : Nat} {dep params key digest idx height ptr len : B256}
    (cap : len.toNat ≤ 32768) (room : Room m f (abiSpace+n)) (keep : Keeps M m f)
    (step : let a := encodeArgs s m (Nat.toB256 (f+36)) dep params key digest idx height ptr len
            let v := callImage a (endOfArgs (Nat.toB256 (f+36)) len)
            ∀ i j, Room v i j → Room d.memory i j ∧ Keeps v d.memory i) :
    ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have r := args_room (s := s) (dep := dep) (params := params) (key := key)
    (digest := digest) (idx := idx) (height := height) (ptr := ptr) room cap
  obtain ⟨g,ready,le,k⟩ := image_room r cap
  obtain ⟨last,k'⟩ := step g n ready
  exact ⟨g,last,le,keep.thenKeep ((args_keep room cap).thenKeep (k.thenKeep k' le) le_rfl) le_rfl⟩

theorem verifier_check {f n : Nat} (space : Room M f (abiSpace+n)) {profile key digest idx height ptr len : B256}
    {pp : Nat} {q : Flat.Storage.Profile} (fork : CoveredFork s.benvStat.fork)
    (hp : profile = Nat.toB256 pp) (at_ : ProfileAt M pp q)
    (run : SFunc.Run prog s (St b (len :: ptr :: height :: idx :: digest :: key :: profile :: tag :: S) M G)
      t_2f7b_c139 (.returned d)) (ok : Good d) : Checked s b M profile key digest idx height ptr len ∧
      d.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have p := run.cut
  ow at p
  obrto p with cap
  · ow at p
    obtain ⟨after,Y,_,hs,lenY,⟨gas,pr⟩,st,p⟩ := capture (k := 194) fork (by decide) rfl rfl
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
    have state : after.state = b.state := by
      have pr' := pr
      rw [hp] at pr'
      obtain ⟨a0,m0,g0,sa0,_,eq0⟩ := presentRun fork space.wf at_ pr'
      rw [eq0]
      exact sa0
    ow at p
    obtain ⟨g,u,enc,p⟩ := enter (k := 153) (by decide) rfl p
    obtain ⟨_,rfl⟩ := encoded enc
    have answer := verifier_answer fork p ok
    have bound : len.toNat ≤ 32768 := by
      have h := B256.toNat_lt len
      rw [← toB256_toNat len] at cap
      onorm at cap
      omega
    onorm at answer
    obtain ⟨answered,room,stor,codes⟩ := answer
    refine ⟨⟨bound,⟨f,space.wf,space.free,space.low,by have := space.high; omega⟩,_,_,_,_,pr,
      ⟨flag,_,st,eqCheck_eq_zero (eqCheck_ne_zero present)⟩,state,answered⟩,stor.trans hs,fun x hx => ?_,?_⟩
    · have hx' : (after.getCode x).toList ≠ [] := by rwa [getCode_of_state state x]
      rw [codes x hx']
      exact getCode_of_state state x
    have kept := presentScratch fork _ _ _ _ _ _ space.wf pr
    obtain ⟨wf,fp,lo,hi⟩ := kept.room space
    simp only [read_snd,read_extend,fp,add_eq,Nat.add_comm 36 f] at room
    refine verifier_memory (f := f) (n := n) bound ?_ ?_ room
    · refine ⟨by mem_disch,?_,lo,hi⟩
      simp only [read_extend,fp]
    · intro i lo' _
      have k := kept.same i (by omega)
      unfold mword at k ⊢
      simp only [read_extend]
      exact k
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
