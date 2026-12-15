import FlatV.LivePreserve
import FlatV.LivePrepare
import FlatV.LiveArgs

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b u : Devm} {M : Mem} {G f k idx id pk depth : Nat}
    {tag len ptr digest : B256} {S : List B256}

/-- The same entry conditions can ask for a generic call result or a
signature accepted by a particular reference verifier. -/
abbrev ApprovalRule :=
  Sevm → Devm → Nat → Nat → Nat → Nat → B256 → B256 → B256 → Prop

/-- The verifier answers on the bytes determined before starting the call. -/
def Approval (s : Sevm) (b : Devm) (id pk idx depth : Nat) (digest ptr len : B256) :=
  let p := evmProfile s b id
  Accepts s b (Nat.toB256 p.adapter).toAdr
    (adapterInputAt p pk digest.toNat idx depth (s.data.sliceD ptr.toNat len.toNat 0))

def Verified (b : Devm) (G f : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (c : Devm) (m : Mem) (g j : Nat), Preserves b c ∧ G ≤ g+3070000 ∧
    Room m j 100000 ∧ f+192+292 ≤ j ∧ (j+28)%32=f%32 ∧ j ≤ m.size ∧ m.size%32=0 ∧
    m.size ≤ f+192+33200 ∧ m.size ≤ j+63 ∧ o = .returned (St c S m g)

/-- Shared verifier path for management and votes, including nonzero
one-time indices. The next free pointer advances by four modulo 32. -/
theorem approve (fork : CoveredFork s.benvStat.fork) (st : u.state = b.state)
    (low : 128 ≤ k) (inside : k+160 ≤ M.size) (apart : k+160 ≤ f)
    (high : f+192 ≤ 50000) (near : f ≤ M.size+32) (upper : M.size ≤ f+63)
    (al : M.size%32=0) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (key : mword M k = Nat.toB256 id) (material : mword M (k+32) = Nat.toB256 pk)
    (height : mword M (k+128) = Nat.toB256 depth)
    (enabled : Enabled s b id) (ok : Approval s b id pk idx depth digest ptr len)
    (cap : len.toNat ≤ 32768) (index : idx < 2^64) (bound : depth < 2^8)
    (stack : S.length ≤ 32) (gas : 3170000 ≤ G) :
    Reaches prog s (St u (len :: ptr :: Nat.toB256 idx :: digest :: Nat.toB256 k :: tag :: S)
      M G) t_1459_c92 (Verified b G f S) := by
  refine verifier fork low inside apart high near upper al wf fp key material height
    (enabled.same st) (by omega) (by omega) ?_
  intro v m g vs ms mh ma wm fm fields paid
  have eq : words s u = words s b := by
    have stor (a : Adr) : u.getStor a = b.getStor a := by
      show (u.state.get a).stor = (b.state.get a).stor
      rw [st]
    exact funext (sto_of_stor stor s.currentTarget)
  have pe : evmProfile s u id = evmProfile s b id := by unfold evmProfile; rw [eq]
  rw [pe] at fields
  have cs := vs.trans st
  have code (a : Adr) : v.getCode a = b.getCode a := by
    unfold Devm.getCode Devm.getAcct
    rw [cs]
  refine args fork (by omega) high ms mh ma wm fm fields (enabled.checked.transport cs.symm)
    (by rw [code]; exact enabled.adapter) (by rw [code]; exact enabled.dependency)
    cap index bound (by wroom) (by omega) ?_
  intro w N j endPtr ws paid' aligned inMem limit extra room ep wire
  rw [show j = j-107+107 by omega]
  refine prepare fork high room aligned inMem cap ep (by wroom) ?_
  intro R n sz wr fr _ length bytes
  have same := ws.trans cs
  unfold Approval at ok
  obtain ⟨c,T,h,cost,pr,ts,wt,ft,run⟩ := answer (G:=j-107)
    (adapter:=Nat.toB256 (evmProfile s b id).adapter)
    (x:=Nat.toB256 (f+192)) (y:=Nat.toB256 (evmProfile s b id).adapter) (z:=Nat.toB256 0)
    (a:=len) (b₁:=ptr) (c:=Nat.toB256 depth) (d:=Nat.toB256 idx)
    (e:=digest) (f:=Nat.toB256 pk) (h:=Nat.toB256 f) (tag:=Nat.toB256 5469)
    (S:=len :: ptr :: Nat.toB256 idx :: digest :: Nat.toB256 k :: tag :: S)
    fork wr (by omega) (by omega) (by omega) (by omega)
    (bytes.trans wire) (ok.same same) (by wroom) (by omega)
  have num : f+192+292 ≤ endPtr.toNat ∧ (endPtr.toNat+28)%32=(f+192)%32 := by
    rw [ep]; exact endOfArgs_num high cap
  have free : mword T 64 = Nat.toB256 endPtr.toNat :=
    (ft.trans fr).trans (toB256_toNat _).symm
  refine ⟨_,⟨c,T,h-33,?_,c,T,h-33,endPtr.toNat,pr.before same,by omega,
    ⟨wt,free,by omega,by omega⟩,num.1,by omega,by omega,by omega,by omega,by omega,rfl⟩,run⟩
  rw [Nat.sub_add_cancel (by omega : 33 ≤ h)]

end Blanc.Lift.FlatSafeOwner.Live
