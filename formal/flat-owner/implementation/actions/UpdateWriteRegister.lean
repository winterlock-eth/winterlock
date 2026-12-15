import FlatV.UpdateWriteContext
import FlatV.UpdateWriteLink

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp G pad n : Nat}
  {domain oldRoot prior authority extra digest epoch count target ptr : Nat}
  {tag : B256} {S : List B256} {P : Outcome → Prop}

theorem register (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (480+n)) (size : M.size = f+pad) (al : M.size%32=0)
    (small : pad < 32) (high : f ≤ 80000) (ht : target < 2^128) (before : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (nz : bindHash prior (contextHash domain target digest epoch count) authority extra ≠ 0)
    (stack : S.length ≤ 21) (gas : 16000 ≤ G)
    (tail : ∀ (m : Mem) g, m.size=f+480+pad → Room m (f+480) n → Keeps M m f →
      G ≤ g+16000 →
      let ctx := contextHash domain target digest epoch count
      Reaches prog s (St b (Nat.toB256 (bindHash prior ctx authority extra) :: Nat.toB256 0 ::
        Nat.toB256 ctx :: Nat.toB256 hp :: Nat.toB256 extra :: Nat.toB256 authority ::
        Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g) t_20f0_c143 P) :
    Reaches prog s (St b (Nat.toB256 domain :: Nat.toB256 0 :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target ::
      tag :: S) M G) t_209f_c143 P := by
  have low := room.low
  have wide := room.high
  obtain ⟨m,g,cost,sz,rm,k,h,run⟩ :=
    encodeContext (n := 288+n) (domain := domain) (b := b) (G := G-45) (tag := Nat.toB256 8371)
      (S := Nat.toB256 0 :: Nat.toB256 hp :: Nat.toB256 extra :: Nat.toB256 authority ::
        Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S)
      (by rw [← Nat.add_assoc]; exact room) size al small high ht before head he hc (by wroom) (by omega)
  rw [show G = G-45+45 by omega]
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 8
  rw [show Bytes.toB256 [32] + Nat.toB256 f = Nat.toB256 (32+f) from add_eq 32 f]
  fby rx_callRet rfl run
  fpay 1
  fwalk 1
  rw [show 192+f=f+32+160 by omega]
  refine hash_value (F := tailAt 19 t_20b3_c143) (f := f) (n := 160) (δ := pad) sz
    rm.wf low (by omega) (by omega) rm.free (by wroom) (by change 111 ≤ _; omega) ?_
  intro m' word g' sz' wf' fp' cost' eq k'
  change _ ≤ g'+111 at cost'
  rw [eq,h]
  refine link (f := f+192) (pad := pad) (n := n) fork ⟨wf',fp',by omega,by omega⟩
    (by omega) (by omega) small (by omega) nz (by wroom) (by omega) ?_
  intro v l sv rv kv spent
  rw [show f+192+288=f+480 by omega] at sv rv
  exact tail v l sv rv (k.thenKeep (k'.thenKeep kv (by omega)) le_rfl) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
