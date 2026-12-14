import FlatV.LiveVerifierGate
import FlatV.LiveVerifierFetch

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {s : Sevm} {b : Devm} {M : Mem} {id G pk height : Nat}
    {tag digest ptr len : B256} {S : List B256} {P : Outcome → Prop}

private theorem verifierCall (room : S.length ≤ 14)
    (tail : Reaches prog s (St b
      (len :: ptr :: Nat.toB256 height :: Nat.toB256 0 :: digest :: Nat.toB256 pk ::
        Nat.toB256 2688 :: Nat.toB256 5248 :: len :: ptr :: Nat.toB256 0 :: digest ::
        Nat.toB256 1408 :: tag :: S) M G) t_227b_c103
        (fun o => ∃ c a h, o = .returned (St c (Nat.toB256 1 :: len :: ptr :: Nat.toB256 0 ::
          digest :: Nat.toB256 1408 :: tag :: S) a (h+33)) ∧ P (.returned (St c S a h)))) :
    Reaches prog s (St b (Nat.toB256 height :: Nat.toB256 pk :: Nat.toB256 2688 ::
      (verifierArgs len ptr digest ++ tag :: S)) M (G+41)) (tailAt 97 t_13ef_c20) P := by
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
    (size : M.size = 2688) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2688)
    (key : mword M 1408 = Nat.toB256 id) (material : mword M 1440 = Nat.toB256 pk)
    (depth : mword M 1536 = Nat.toB256 height) (enabled : Enabled s b id)
    (room : S.length ≤ 14) (gas : 30000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, u.state = b.state → m.size = 2880 →
      Mem.Wf m → mword m 64 = Nat.toB256 2880 → Config.ProfileAt m 2688 (evmProfile s b id) →
      G ≤ g+30000 → Reaches prog s (St u
      (len :: ptr :: Nat.toB256 height :: Nat.toB256 0 :: digest :: Nat.toB256 pk ::
        Nat.toB256 2688 :: Nat.toB256 5248 :: len :: ptr :: Nat.toB256 0 :: digest ::
        Nat.toB256 1408 :: tag :: S) m g) t_227b_c103
        (fun o => ∃ c a h, o = .returned (St c (Nat.toB256 1 :: len :: ptr :: Nat.toB256 0 ::
          digest :: Nat.toB256 1408 :: tag :: S) a (h+33)) ∧ P (.returned (St c S a h)))) :
    Reaches prog s (St b (len :: ptr :: Nat.toB256 0 :: digest :: Nat.toB256 1408 :: tag :: S) M G)
      t_137c_c91 P := by
  have space : Room M 2688 192 := ⟨wf,fp,by decide,by decide⟩
  refine verifierGate (len := len) (ptr := ptr) (digest := digest) (tag := tag)
    fork size space key enabled.gate room (by omega) ?_
  intro u m0 g0 us sz0 sp0 k0 fee0
  refine verifierInit (id := id) (pk := pk) (height := height) fork sz0 sp0
    ((k0 1408 (by decide) (by decide)).trans key)
    ((k0 1440 (by decide) (by decide)).trans material)
    ((k0 1536 (by decide) (by decide)).trans depth) room (by omega) ?_
  intro m g1 sz sp fee1
  refine verifierFetch (id := id) (M := m) fork sz
    (by simp only [verifierArgs,List.cons_append,List.nil_append]; wroom) (by omega) ?_
  intro v g vs fee
  have state := vs.trans us
  have size' : (profileBuffer s u m 2688 id).size = 2880 := by
    rw [profileSize (δ:=0) s u id (by decide) (by decide) (by omega) (by omega),sz]
    decide
  obtain ⟨post,_,fields⟩ := profileFrame (n := 0) s u id sp
  have wordsEq : words s u = words s b :=
    funext (sto_of_stor (congrFun (fromState us)) s.currentTarget)
  have prof : evmProfile s u id = evmProfile s b id := by
    unfold evmProfile; rw [wordsEq]
  rw [prof] at fields
  rw [show g = g-41+41 by omega]
  exact verifierCall room (tail _ _ _ state size' post.wf post.free fields (by omega))

end Blanc.Lift.FlatSafeOwner.Live
