import FlatV.VoteDigestRun
namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G f limit : Nat} {tag : B256} {S : List B256}

private theorem done {free : Nat} (paid : limit ≤ G+20000) (upper : G ≤ limit)
    (al : M.size%32=0) (lo : free ≤ M.size) (hi : M.size ≤ free+63) :
    Reaches prog s (St b (tag :: S) M (G+8)) .ret (Finished limit free) :=
  ⟨_,⟨St b S M G,rfl,paid,upper,al,lo,hi⟩,rx_ret⟩

macro "digestSize " sz:term : tactic => `(tactic|
  (have size := $sz; simp only [Mem.size_write_word_at,size] <;> decide))

macro "digestStore " j:num "," n:num "," c:num "," sz:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $j) (n := $n) (c := $c) rfl (by digestSize $sz) rfl rfl)

macro "digestLength " j:num "," len:num "," n:num "," sz:term : tactic => `(tactic|
  fby rx_mloadN (i' := $j) (v := Nat.toB256 $len) (n := $n) rfl
    (by digestSize $sz) (by decide) (by decide)
    (by rw [read_write_disj (by mem_disch) (.inr (by rw [B256.length_toBytes]; decide))]
        exact (congrArg Bytes.toB256 (read_write_self (by mem_disch) (B256.length_toBytes _).symm)).trans
          (B256.toB256_toBytes _)) (by wroom))

macro "digestHash " j:num "," len:num "," n:num "," c:num "," sz:term : tactic => `(tactic|
  fby rx_keccakN (i' := $j) (sz' := $len) (n := $n) (c := $c) rfl rfl
    (by digestSize $sz) (by decide) (by decide) rfl rfl (by wroom))

local macro "finalSteps " off:num "," a:num "," b:num "," c:num "," first:num "," second:num ","
    third:num "," last:num "," ca:num "," cb:num "," sz:term "," fp:term : tactic => `(tactic|
  (fpay 300
   fwalk 2
   fby rx_mloadN (i' := 64) (v := Nat.toB256 $off) rfl $sz (by decide) (by decide) $fp (by wroom)
   fwalk 4
   digestStore $a, $first, $ca, $sz
   fwalk 5
   digestStore $b, $second, $cb, $sz
   fwalk 5
   digestStore $c, $third, 6, $sz
   fwalk 6
   fby rx_mloadN (i' := 64) (n := $last) (v := Nat.toB256 $off) rfl
     (by digestSize $sz) (by decide) (by decide) (by mem_simp; exact $fp) (by wroom)
   fwalk 6
   digestStore $off, $last, 3, $sz
   fwalk 2
   digestStore 64, $last, 3, $sz
   fwalk 1
   digestLength $off, 66, $last, $sz
   fwalk 3
   digestHash $a, 66, $last, 48, $sz
   fwalk 10
   refine done (by omega) (by omega) ?_ ?_ ?_
   all_goals digestSize $sz))

theorem finalHash {body t dom u z ptr flag caller : B256}
    (size : (f = 352 ∧ M.size = 352) ∨ (f = 640 ∧ M.size = 672))
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (stack : S.length ≤ 24)
    (gas : 300 ≤ G) (spent : limit ≤ G+19000) (upper : G ≤ limit) :
    Reaches prog s (St b (body :: t :: dom :: u :: z :: ptr :: flag :: caller :: tag :: S) M G)
      t_266c_c44 (Finished limit (f+98)) := by
  rcases size with ⟨rfl,sz⟩ | ⟨rfl,sz⟩
  · finalSteps 352, 384, 386, 418, 352, 416, 448, 480, 9, 6, sz, fp
  · finalSteps 640, 672, 674, 706, 672, 704, 736, 768, 6, 7, sz, fp

end Blanc.Lift.FlatSafeOwner.Live.Vote
