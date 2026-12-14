import Flat.Safe.Reserve
import Flat.Local.Networks

namespace Flat.Safe.Examples
open Flat.Local.Networks Reserve

def alice : Account := ⟨1,42⟩
def a : Tx := ⟨alice,10,1⟩
def b : Tx := ⟨alice,10,2⟩
def c : Tx := ⟨alice,10,3⟩
def remote : Tx := ⟨⟨2,42⟩,10,1⟩

-- Toy distinct digest labels for these vectors only.
def hash (t : Tx) :=
  t.account.chain * 100000 + t.account.safe * 1000 + t.nonce * 10 + t.body

def world : World where
  verify := fun _ _ _ => false
  wots := fun v root o id gen acct start height index digest sig =>
    v == 0 && root == 201 && o == 99 && id == 2 && gen == 2 && acct == alice &&
    start == 10 && height == 3 && sig == [index,digest]

def localRules : Local.Rules := { rules with approvals := fun _ _ => world }
def book : Local.Book := fun g => if g = 1 then second else genesis g

def config : Safe.Rules :=
  ⟨alice,[99],1,hash,winterlock localRules book hash⟩

-- Each test maps the returned key index to the 'which' bit. The symbolic
-- signature carries both the actual index and the exact message digest.
def voteFor (t : Tx) (i : Nat) : Vote :=
  ⟨99,1,second,⟨2,2,t.account,.tx t.nonce ⟨i % 2,by omega⟩,hash t,[i,hash t]⟩⟩

def send (t : Tx) (i : Nat) : Attempt := ⟨t,[voteFor t i],true,false,true⟩
def pick (t : Tx) := (Restore.pay Restore.snapshot (hash t)).map Prod.snd

/-- Two independent honest copies use the existing device decision rule.
Both signatures can have escaped before either transaction commits. -/
theorem two_copies :
    hash a ≠ hash b ∧ pick a = some 0 ∧ pick b = some 0 ∧
    commits config 10 (send a 0) = true ∧ commits config 10 (send b 0) = true ∧
    commits config (advance config 10 (send a 0)) (send b 0) = false ∧
    commits config (advance config 10 (send b 0)) (send a 0) = false := by decide

def revertedA := { send a 0 with innerSuccess := false }
theorem failed_attempt :
    advance config 10 revertedA = 10 ∧
    commits config (advance config 10 revertedA) (send b 0) = true ∧
    advance config 10 { revertedA with allowsFailure := true } = 11 ∧
    advance config 10 { send a 0 with otherChecks := false } = 10 := by decide

def otherVote : Vote := { voteFor a 0 with owner := 100 }
def twoOwners : Safe.Rules := { config with
  owners := [99,100]
  threshold := 2
  verify := fun t v => if v.owner = 100 then t == a else config.verify t v }

theorem threshold_and_domain :
    check twoOwners a [voteFor a 0] = false ∧
    check twoOwners a [voteFor a 0,voteFor a 1] = false ∧
    check twoOwners a [otherVote,voteFor a 0] = false ∧
    check twoOwners a [voteFor a 0,otherVote] = true ∧
    check config b [voteFor a 0] = false ∧
    check config remote [voteFor remote 0] = false ∧
    check config a [voteFor a 2] = false := by decide

def emptyLog := Device.OneTime.Dev.new Restore.snapshot
def request (d : Log) (t : Tx) := reserve d t.nonce (hash t)
def firstLog := (request emptyLog a).map Prod.fst
def both := firstLog.bind fun d => (request d b).map Prod.fst
def index (d : Option Log) (t : Tx) := (d.bind fun x => request x t).map fun p => p.2.index

/-- Lost acknowledgement. No signature for A need exist. The receipt already
fixes its leaf. Retries can recover either choice. A third digest is refused. -/
theorem lost_reply :
    index (some emptyLog) a = some 0 ∧ index firstLog b = some 1 ∧
    index both a = some 0 ∧ index both b = some 1 ∧ index both c = none ∧
    index both {c with nonce := 11} = some 2 ∧
    commits config 10 (send a 0) = true ∧ commits config 10 (send b 1) = true := by decide

/-- Deliberately alias one tree secret across contexts. Splitting its log
by chain or restoring the service from the empty snapshot loses the property. -/
theorem split_log :
    hash a ≠ hash remote ∧
    index (some emptyLog) a = some 0 ∧ index (some emptyLog) remote = some 0 ∧
    index firstLog remote = some 1 ∧ index (some emptyLog) b = some 0 := by decide

/-- Two leaves at one nonce cannot serve every possible offline choice
from the same snapshot. Even a digest-dependent picker must collide on
some pair of these three distinct, individually executable proposals. -/
theorem offline_limit (pickLeaf : Tx → Fin 2) :
    ∃ x y, x.nonce = 10 ∧ y.nonce = 10 ∧ hash x ≠ hash y ∧
      pickLeaf x = pickLeaf y ∧ commits config 10 (send x (pickLeaf x).val) = true ∧
      commits config 10 (send y (pickLeaf y).val) = true := by
  have accept : ∀ i : Fin 2, commits config 10 (send a i.val) = true ∧
      commits config 10 (send b i.val) = true ∧ commits config 10 (send c i.val) = true := by decide
  have pair : pickLeaf a = pickLeaf b ∨ pickLeaf a = pickLeaf c ∨ pickLeaf b = pickLeaf c := by omega
  rcases pair with ab | ac | bc
  · exact ⟨a,b,rfl,rfl,by decide,ab,(accept _).1,(accept _).2.1⟩
  · exact ⟨a,c,rfl,rfl,by decide,ac,(accept _).1,(accept _).2.2⟩
  · exact ⟨b,c,rfl,rfl,by decide,bc,(accept _).2.1,(accept _).2.2⟩

end Flat.Safe.Examples
