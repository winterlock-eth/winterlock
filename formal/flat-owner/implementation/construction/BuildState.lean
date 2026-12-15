import FlatV.BuildWalk
import FlatV.InitCalls
import FlatV.LiveCode

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem hash_log (b : Devm) (l : Log) (a : Adr) : extHash (b.addLog l) a = extHash b a := rfl

theorem hash_store (s : Sevm) (b : Devm) (k v : B256) (a : Adr) :
    extHash (afterSstore s b k v) a = extHash b a := by
  obtain ⟨st,h⟩ := afterSstore_getAcct (sevm := s) (b := b) (key := k) (value := v) a
  unfold extHash Devm.getCode
  rw [h]
  rfl

theorem hash_load (s : Sevm) (b : Devm) (k : B256) (a : Adr) :
    extHash (afterSload s b k) a = extHash b a := by
  unfold afterSload
  split <;> rfl

def Pinned (b : Devm) : Prop :=
  extHash b FlatProxy.implementation.toAdr = Bytes.keccak FlatSafeOwner.code.data.toList

theorem Pinned.state {b c : Devm} (pin : Pinned b) (eq : c.state = b.state) : Pinned c := by
  unfold Pinned extHash Devm.getCode Devm.getAcct at *
  rwa [eq]

macro "fread " i:num " memsz " n:num : tactic => `(tactic|
  fby rx_mloadN (i' := $i) (n := $n) rfl (by first | assumption |
    simp only [Mem.size_write_word_at, *] <;> decide)
    (by decide) (by decide) rfl (by wroom))

macro "fwrite " i:num " memsz " n:num " fee " c:num : tactic => `(tactic|
  fby rx_mstoreN (i' := $i) (n := $n) (c := $c) rfl (by first | assumption |
    simp only [Mem.size_write_word_at, *] <;> decide)
    (by decide) rfl)

end Blanc.Lift.Init.Member
