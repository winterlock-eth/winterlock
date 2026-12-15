import FlatV.ViewGuard
import FlatV.ViewProxy

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm FlatProxy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {initial u : Devm} {owner id pin base threshold : Nat} {msg : Msg}

private theorem wordBounds (b : Devm) (addr : Adr) (z : Nat) :
    let r := lookupData (sto b addr) z
    r.id < 2^256 ∧ r.stamp < 2^256 := by
  dsimp only [lookupData]
  split_ifs
  · exact ⟨B256.toNat_lt _,B256.toNat_lt _⟩
  all_goals decide

/-- Canonical live fields at hook entry, including blank stale rows. -/
def rows (b : Devm) (owner id : Nat) : Bundle.Live :=
  let addr := (Nat.toB256 owner).toAdr
  let r := lookupData (sto b addr) id
  ⟨⟨r.id,(wordBounds b addr id).1⟩,⟨r.stamp,(wordBounds b addr id).2⟩,
    ⟨sto b addr (mapSlot id 7),sto_lt ..⟩⟩

/-- Only owners actually present in the threshold headers must have
nonempty code at hook entry, hash binding and a nonprecompile address. -/
def Pinned (s : Sevm) (initial : Devm) (pin base threshold : Nat) (image : ByteArray) :=
  ∀ owner, owner < 2^160 → Bundle.Header s base threshold owner →
    let addr := (Nat.toB256 owner).toAdr
    (initial.getCode addr).toList ≠ [] ∧ s.benvStat.rules.isPrecomp addr = false ∧
    (CodeMatches initial addr (Nat.toB256 pin) → initial.getCode addr = image)

private theorem pinnedAt {image : ByteArray} (pinned : Pinned s initial pin base threshold image)
    (same : Bundle.StableFrame initial u) (addr : owner < 2^160)
    (header : Bundle.Header s base threshold owner)
    (matched : CodeMatches u (Nat.toB256 owner).toAdr (Nat.toB256 pin)) :
    u.getCode (Nat.toB256 owner).toAdr = image ∧
    s.benvStat.rules.isPrecomp (Nat.toB256 owner).toAdr = false := by
  obtain ⟨nz,regular,binding⟩ := pinned owner addr header
  have eq := same.code _ nz
  unfold CodeMatches at matched
  rw [eq] at matched
  exact ⟨eq.trans (binding matched),regular⟩

/-- Prefix gas and return-buffer bounds for successful member row calls.
The outcome of DELEGATECALL and the row bytes are derived. -/
def ReadResources (input : Nat → Bytes) (s : Sevm) (initial : Devm) :=
  ∀ (msg : Msg) (d : Devm) (id : Nat), id < 2^128 → msg.code = runtime →
    msg.data = input id → msg.benv.stat = s.benvStat →
    msg.depth = s.depth - 1 → msg.value = 0 → msg.isStatic = true →
    Bundle.StableFrame initial (initDevm msg) →
    Exec 0 (initSevm msg) (initDevm msg) (.ok d) →
    ∃ g, msg.gas = g + beforeCost (initSevm msg) ∧ access (initDevm msg) ≤ g ∧
      Relay body (initSevm msg) (initDevm msg) g

abbrev Resources := ReadResources Bundle.rowInput
abbrev HistoryResources := ReadResources Bundle.historyInput

theorem plain {image : ByteArray} (size : image.size ≠ eoaDelegatedCodeLength) :
    getDelegatedCodeAddress image = none := by
  unfold getDelegatedCodeAddress
  rw [ite_eq_right (fun h => size h.1)]

private theorem reply {d : Devm} (image : msg.code = code)
    (fork : CoveredFork msg.benv.stat.fork) (data : msg.data = Bundle.rowInput id)
    (target : msg.currentTarget = (Nat.toB256 owner).toAdr)
    (same : Bundle.StableFrame initial (initDevm msg)) (small : id < 2^128)
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok d)) :
    Bundle.RowOutput d.output (rows initial owner id) := by
  have eq : sto (initDevm msg) (initSevm msg).currentTarget = sto initial (Nat.toB256 owner).toAdr := by
    rw [show (initSevm msg).currentTarget = _ from target]
    exact funext (sto_of_stor (congrFun same.stor) _)
  apply guardReply (s:=initSevm msg) (b:=initDevm msg) image ⟨rfl,rfl⟩ fork data small run
  all_goals rw [eq]; rfl

private theorem historyReply {d : Devm} (image : msg.code = code)
    (fork : CoveredFork msg.benv.stat.fork) (data : msg.data = Bundle.historyInput id)
    (target : msg.currentTarget = (Nat.toB256 owner).toAdr)
    (same : Bundle.StableFrame initial (initDevm msg)) (small : id < 2^128)
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok d)) :
    d.output = toU8 (be 32 (rows initial owner id).root.val) := by
  have eq : sto (initDevm msg) (initSevm msg).currentTarget = sto initial (Nat.toB256 owner).toAdr := by
    rw [show (initSevm msg).currentTarget = _ from target]
    exact funext (sto_of_stor (congrFun same.stor) _)
  apply guardHistoryReply (live := rows initial owner id) (s:=initSevm msg) (b:=initDevm msg) image ⟨rfl,rfl⟩ fork data small run
  rw [eq]; rfl

/-- The proxy and direct execution arguments depend only on the calldata
and the postcondition proved for the implementation getter. -/
private def ReadReply (initial : Devm) (input : Nat → Bytes) (output : Bytes → Bundle.Live → Prop) :=
  ∀ {msg : Msg} {d : Devm} {id owner : Nat}, msg.code = code → CoveredFork msg.benv.stat.fork →
    msg.data = input id → msg.currentTarget = (Nat.toB256 owner).toAdr →
    Bundle.StableFrame initial (initDevm msg) → id < 2^128 →
    Exec 0 (initSevm msg) (initDevm msg) (.ok d) → output d.output (rows initial owner id)

variable {input : Nat → Bytes} {output : Bytes → Bundle.Live → Prop}

private theorem memberRead (read : ReadReply initial input output)
    (fits : ∀ id, (input id).length < 2^256) (fork : CoveredFork s.benvStat.fork) (depth : 1 < s.depth)
    (pinned : Pinned s initial pin base threshold runtime)
    (installed : initial.getCode implementation.toAdr = code)
    (resources : ReadResources input s initial) :
    Bundle.ReadAnswers s initial pin base threshold (rows initial) input output := by
  intro u owner id stable addr small header matched out answer
  obtain ⟨image,regular⟩ := pinnedAt pinned stable addr header matched
  have size := show (u.getCode (Nat.toB256 owner).toAdr).size ≠ eoaDelegatedCodeLength by
    rw [image,runtime_len]; decide
  obtain ⟨m,mc,data,stat,state,value,static,target,childDepth,d,⟨run⟩,ret⟩ :=
    StaticAnswered.runAt answer (plain size) regular
  have same := stable.trans (Bundle.StableFrame.of_state state)
  have present : (initDevm m).state.getCode implementation.toAdr = body.val := by
    change (initDevm m).getCode implementation.toAdr = code
    rw [same.code _ (by
      rw [installed]
      intro h
      have n := code_size
      rw [ByteArray.size_eq_length_toList,h] at n
      cases n),installed]
  have covered : CoveredFork m.benv.stat.fork := by rw [stat]; exact fork
  have bound : (initSevm m).data.length < 2^256 := by
    change m.data.length < _
    rw [data]
    exact fits id
  obtain ⟨g,gas,paid,relay⟩ :=
    resources m d id small (mc.trans image) data stat childDepth value static same run
  obtain ⟨raw,⟨ok⟩,output⟩ := delegated (body:=body) (s:=initSevm m) (b:=initDevm m)
    (mc.trans image) present covered (by change m.depth ≠ 0; omega) ⟨rfl,rfl⟩ rfl
    bound gas paid relay run
  rw [← ret,← output]
  exact read (msg:=childAt body (initSevm m) (initDevm m) g (grant (initDevm m) g))
    rfl covered data target (same.trans (Bundle.StableFrame.of_state rfl)) small ok

private theorem directRead (read : ReadReply initial input output) (fork : CoveredFork s.benvStat.fork)
    (pinned : Pinned s initial pin base threshold code) :
    Bundle.ReadAnswers s initial pin base threshold (rows initial) input output := by
  intro u owner id stable addr small header matched out answer
  obtain ⟨image,regular⟩ := pinnedAt pinned stable addr header matched
  have size := show (u.getCode (Nat.toB256 owner).toAdr).size ≠ eoaDelegatedCodeLength by
    rw [image,code_size]; decide
  obtain ⟨m,mc,data,stat,state,_,_,target,_,d,⟨run⟩,ret⟩ :=
    StaticAnswered.runAt answer (plain size) regular
  rw [← ret]
  exact read (msg:=m) (mc.trans image) (by rw [stat]; exact fork) data target
    (stable.trans (Bundle.StableFrame.of_state state)) small run

theorem memberAnswers (fork : CoveredFork s.benvStat.fork) (depth : 1 < s.depth)
    (pinned : Pinned s initial pin base threshold runtime)
    (installed : initial.getCode implementation.toAdr = code)
    (resources : Resources s initial) :
    Bundle.Answers s initial pin base threshold (rows initial) :=
  memberRead (input:=Bundle.rowInput) (output:=Bundle.RowOutput)
    (fun {_ _ _ _} => reply) (by intro i; rw [Bundle.rowInput,List.length_append,toU8_length,be_length]; decide)
    fork depth pinned installed resources

theorem directAnswers (fork : CoveredFork s.benvStat.fork)
    (pinned : Pinned s initial pin base threshold code) :
    Bundle.Answers s initial pin base threshold (rows initial) :=
  directRead (input:=Bundle.rowInput) (output:=Bundle.RowOutput)
    (fun {_ _ _ _} => reply) fork pinned

theorem memberHistoryAnswers (fork : CoveredFork s.benvStat.fork) (depth : 1 < s.depth)
    (pinned : Pinned s initial pin base threshold runtime)
    (installed : initial.getCode implementation.toAdr = code)
    (resources : HistoryResources s initial) :
    Bundle.HistoryAnswers s initial pin base threshold (rows initial) :=
  memberRead (input:=Bundle.historyInput) (output:=(fun bs l => bs = toU8 (be 32 l.root.val)))
    (fun {_ _ _ _} => historyReply) (by intro i; rw [Bundle.historyInput,List.length_append,toU8_length,be_length]; decide)
    fork depth pinned installed resources

theorem directHistoryAnswers (fork : CoveredFork s.benvStat.fork)
    (pinned : Pinned s initial pin base threshold code) :
    Bundle.HistoryAnswers s initial pin base threshold (rows initial) :=
  directRead (input:=Bundle.historyInput) (output:=(fun bs l => bs = toU8 (be 32 l.root.val)))
    (fun {_ _ _ _} => historyReply) fork pinned

end Blanc.Lift.FlatSafeOwner.Views
