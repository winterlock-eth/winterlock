import FlatV.LiveVerifierGate
import FlatV.LiveVerifierFetch

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {s : Sevm} {b : Devm} {M : Mem} {id G pk height f k idx : Nat}
    {tag digest ptr len : B256} {S : List B256} {P : Outcome → Prop}

private theorem verifierCall (room : S.length ≤ 32)
    (tail : Reaches prog s (St b
      (len :: ptr :: Nat.toB256 height :: Nat.toB256 idx :: digest :: Nat.toB256 pk ::
        Nat.toB256 f :: Nat.toB256 5248 :: len :: ptr :: Nat.toB256 idx :: digest ::
        Nat.toB256 k :: tag :: S) M G) t_227b_c103
        (fun o => ∃ c a h, o = .returned (St c (Nat.toB256 1 :: len :: ptr :: Nat.toB256 idx ::
          digest :: Nat.toB256 k :: tag :: S) a (h+33)) ∧ P (.returned (St c S a h)))) :
    Reaches prog s (St b (Nat.toB256 height :: Nat.toB256 pk :: Nat.toB256 f ::
      (verifierArgs len ptr digest idx k ++ tag :: S)) M (G+41)) (tailAt 97 t_13ef_c20) P := by
  obtain ⟨_,⟨c,a,h,rfl,post⟩,run⟩ := tail
  refine ⟨_,post,?_⟩
  simp only [verifierArgs,List.cons_append,List.nil_append]
  owalk 11
  refine rx_callRet rfl run ?_
  owalk 2
  refine rx_branchTo_succ (g := t_14b6_c21) (by decide) rfl ?_
  owalk 6
  exact rx_ret

/-- Recheck the two admission predicates, load the six profile fields,
and pass the exact proof slice, material, height and digest to the adapter
helper. A true result resumes the caller after five pops and the jump. -/
theorem verifier (fork : CoveredFork s.benvStat.fork)
    (low : 128 ≤ k) (inside : k+160 ≤ M.size) (apart : k+160 ≤ f)
    (high : f+192 ≤ 50000) (near : f ≤ M.size+32) (upper : M.size ≤ f+63)
    (al : M.size%32=0) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (key : mword M k = Nat.toB256 id) (material : mword M (k+32) = Nat.toB256 pk)
    (depth : mword M (k+128) = Nat.toB256 height) (enabled : Enabled s b id)
    (room : S.length ≤ 32) (gas : 30000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, u.state = b.state →
      f+192 ≤ m.size → m.size ≤ f+192+31 → m.size%32=0 →
      Mem.Wf m → mword m 64 = Nat.toB256 (f+192) → Config.ProfileAt m f (evmProfile s b id) →
      G ≤ g+30000 → Reaches prog s (St u
      (len :: ptr :: Nat.toB256 height :: Nat.toB256 idx :: digest :: Nat.toB256 pk ::
        Nat.toB256 f :: Nat.toB256 5248 :: len :: ptr :: Nat.toB256 idx :: digest ::
        Nat.toB256 k :: tag :: S) m g) t_227b_c103
        (fun o => ∃ c a h, o = .returned (St c (Nat.toB256 1 :: len :: ptr :: Nat.toB256 idx ::
          digest :: Nat.toB256 k :: tag :: S) a (h+33)) ∧ P (.returned (St c S a h)))) :
    Reaches prog s (St b (len :: ptr :: Nat.toB256 idx :: digest :: Nat.toB256 k :: tag :: S) M G)
      t_137c_c91 P := by
  have space : Room M f 192 := ⟨wf,fp,by omega,by omega⟩
  refine verifierGate (len := len) (ptr := ptr) (digest := digest) (tag := tag)
    fork low inside apart al space key enabled.gate room (by omega) ?_
  intro u m0 g0 us sz0 sp0 k0 fee0
  refine verifierInit (id := id) (pk := pk) (height := height) fork low (by omega) apart (by omega) sp0
    ((k0 k low (by omega)).trans key)
    ((k0 (k+32) (by omega) (by omega)).trans material)
    ((k0 (k+128) (by omega) (by omega)).trans depth) room (by omega) ?_
  intro m g1 sz sp fee1
  refine verifierFetch (id := id) (M := m) fork (by omega) high (by omega)
    (by simp only [verifierArgs,List.cons_append,List.nil_append]; wroom) (by omega) ?_
  intro v g vs fee
  have state := vs.trans us
  let δ := (32 - f%32)%32
  have align : (f+δ)%32 = 0 := by unfold δ; omega
  have small : δ < 32 := Nat.mod_lt _ (by decide)
  have size' := profileSize (M := m) s u id align small (by omega) (by omega)
  obtain ⟨post,_,fields⟩ := profileFrame (n := 0) s u id sp
  have wordsEq : words s u = words s b :=
    funext (sto_of_stor (congrFun (fromState us)) s.currentTarget)
  have prof : evmProfile s u id = evmProfile s b id := by
    unfold evmProfile; rw [wordsEq]
  rw [prof] at fields
  rw [show g = g-41+41 by omega]
  refine verifierCall room (tail _ _ _ state ?_ ?_ ?_ post.wf post.free fields (by omega))
  all_goals rw [size']; omega

end Blanc.Lift.FlatSafeOwner.Live
