import FlatV.LiveReply

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u : Devm} {M : Mem} {G : Nat}
    {x y z a b₁ c d e f h tag adapter n : B256} {S : List B256} {input : Bytes}

structure Accepts (s : Sevm) (b : Devm) (addr : Adr) (input : Bytes) : Prop where
  depth : s.depth ≠ 0
  plain : getDelegatedCodeAddress (b.state.getCode addr) = none
  regular : s.benvStat.rules.isPrecomp addr = false
  answer : Answers s b.state addr input (toU8 (be 32 1))

theorem Accepts.same {addr : Adr} (ok : Accepts s b addr input)
    (st : u.state = b.state) : Accepts s u addr input :=
  ⟨ok.depth,by rw [st]; exact ok.plain,ok.regular,by rw [st]; exact ok.answer⟩

structure Preserves (b u : Devm) : Prop where
  stor : ∀ a, u.getStor a = b.getStor a
  code : ∀ a, (b.getCode a).toList ≠ [] → u.getCode a = b.getCode a

theorem answer {i : Nat} (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (aligned : M.size%32=0) (lo : 32 ≤ i) (high : i ≤ 65536) (inside : i + n.toNat ≤ M.size)
    (wire : (M.read i n.toNat).1 = input)
    (ok : Accepts s b adapter.toAdr input)
    (stack : S.length ≤ 40) (gas : 3100000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+3002700 ∧ Preserves b u ∧
      m.size = M.size ∧ Mem.Wf m ∧ mword m 64 = mword M 64 ∧
      SFunc.RunExact prog s (St b
        (Nat.toB256 3000000 :: adapter :: Nat.toB256 i :: n :: Nat.toB256 0 :: Nat.toB256 32 ::
          x :: y :: z :: a :: b₁ :: c :: d :: e :: f :: h :: tag :: S) M G)
        (tailAt 37 t_22c8_c40) (.returned (St u (Nat.toB256 1 :: S) m g)) := by
  have offset : (Nat.toB256 i).toNat = i := by onorm
  obtain ⟨u,step,post,cost,code⟩ := call_capped (G:=G) (g:=Nat.toB256 3000000)
    (t:=adapter) (ii:=Nat.toB256 i) (is:=n) (oi:=Nat.toB256 0) (os:=Nat.toB256 32)
    (S:=x :: y :: z :: a :: b₁ :: c :: d :: e :: f :: h :: tag :: S)
    fork ok.depth (by wroom) rfl rfl aligned (by rw [offset]; exact inside)
    (by change 0+32 ≤ _; omega) ok.plain ok.regular
      (by rw [offset,wire]; exact ok.answer) gas
  let m := (M.extends [(i,n.toNat),(0,32)]).write 0 ((toU8 (be 32 1)).take 32)
  have size : m.size = M.size := by
    refine (Mem.size_write_of_size (len:=32) ?_ aligned (by decide)).trans
      (memExtSize_of_le aligned (by omega))
    exact memExtsSize_two (j:=0) (t:=32) aligned inside (by omega)
  have read : mword m 0 = 1 ∧ mword m 64 = mword M 64 := by
    unfold m mword
    rw [List.take_of_length_le (by decide)]
    constructor <;> mem_simp
    rfl
  refine ⟨u,m,u.gasLeft-68,by omega,⟨post.stor,code⟩,size,by unfold m; mem_disch,read.2,?_⟩
  refine rx_staticcall_at fork step post ?_
  rw [offset]
  have result := reply (S:=S) (G:=u.gasLeft-68) (x:=x) (y:=y) (z:=z)
    (a:=a) (b₁:=b₁) (c:=c) (d:=d) (e:=e) (f:=f) (h:=h) (tag:=tag)
    fork post.returnData (by omega : 32 ≤ m.size) (by omega) read.1 stack
  rw [Nat.sub_add_cancel (by omega : 68 ≤ u.gasLeft)] at result
  exact result

end Blanc.Lift.FlatSafeOwner.Live
