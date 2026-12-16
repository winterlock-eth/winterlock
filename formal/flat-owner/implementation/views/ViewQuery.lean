import FlatV.ViewEntry
import FlatV.ViewHistory
import FlatV.ViewRow

/-! Every successful `historyRoot` and `rowAt` call, without gas or hash
premises: the argument fits `uint128`, storage is unchanged and the output
is the getter's value. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Exact bytes for every successful `historyRoot` call. -/
theorem historyRoot (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = historySelector)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 < 2^128 ∧ d.getStor = b.getStor ∧
      d.output = toU8 (be 32 (Edit.historyOf s b (cdw s 4))) := by
  unfold historySelector at sel
  have preserved := Routes.view_storage image fresh fork run (by rw [sel]; decide)
  have hS := fork.shanghaiOnwards
  obtain ⟨k, g, S, M, G, ek, hk, rfl, p⟩ := entered image fresh fork run
  rw [sel] at ek
  obtain rfl : k = 222 := by rw [← ek]; decide
  have hk' : prog[222]? = some t_031f_c222 := rfl
  obtain rfl := Option.some.inj (hk'.symm.trans hk)
  ow at p
  obtain ⟨_, _, dec, p⟩ := Edit.call (k := 94) (by decide) rfl p
  onorm at dec
  obtain ⟨_, rfl, hn⟩ := id_decode dec
  clear dec
  ow at p
  obtain ⟨_, _, hr, p⟩ := Edit.call (k := 95) (by decide) rfl p
  obtain ⟨a, m, g, fe, _, _, rfl, room, flo, fhi, _⟩ :=
    Edit.historyRun (n := 32) fork (by omega)
      ⟨startRoom.wf, startRoom.free, startRoom.low, by norm_num⟩ hr
  clear hr
  obtain ⟨_, fp, _, _⟩ := room
  ow at p
  obtain ⟨_, p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_, eq, out, _⟩ := ric_return p
  cases eq
  onorm at out
  simp only [fp] at out
  onorm at out
  simp (disch := mem_disch) only [read_snd, read_extend, read_write_disj, fp] at out
  onorm at out
  have length : (2^256 + (32 + fe) - fe) % 2^256 = 32 := by omega
  simp only [Nat.reducePow] at length
  rw [length, read_write_word (by mem_disch)] at out
  exact ⟨hn, preserved, out⟩

/-- The `Row` encoder (entry 101, tail 179) backwards: the nine words at the
free pointer `fe`, the end `fe + 288` on the stack, the free pointer kept. -/
theorem encode {x y fe : Nat} {r : RowData} (row : RowAt M 128 fe x y r) (room : Room M fe 288)
    (bounds : Widths r)
    (run : SFunc.Run prog s (St b (Nat.toB256 fe :: Nat.toB256 x :: tag :: S) M G) t_40b7_c101
      (.returned d)) :
    d.stack = Nat.toB256 (fe + 288) :: S ∧ (d.memory.read 64 32).1.toB256 = Nat.toB256 fe ∧
      (d.memory.read fe 288).1 = abiRow r := by
  obtain ⟨wf, free, low, high⟩ := room
  obtain ⟨rlo, rhi, qlo, qhi, ptr, stamp, era, epoch, id, material, scope, start, height, rights⟩ := row
  obtain ⟨wsc, wst, whe, wri, wer, wep⟩ := bounds
  unfold mword at ptr stamp era epoch id material scope start height rights
  have p := run.cut
  ow at p
  obtain ⟨_, p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [List.set, ptr, read_snd, read_extend] at p
  onorm at p
  simp (disch := mem_disch) only [read_write_disj, read_extend] at p
  simp only [id, material, scope, start, height, rights] at p
  onorm at p
  ow at p
  obtain ⟨_, eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_write_disj, read_extend, read_snd, stamp, era, epoch] at eq
  onorm at eq
  simp only [List.set] at eq
  cases eq
  refine ⟨rfl, ?_, ?_⟩
  · rw [St.memory]
    mem_simp
    exact free
  rw [St.memory, read_288]
  simp (disch := mem_disch) only [read_write_disj, read_write_word, read_extend, ← toU8_append, abiRow,
    rowWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Exact bytes for every successful `rowAt` call, including stale rows. -/
theorem rowAt (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = rowSelector)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 < 2^128 ∧ d.getStor = b.getStor ∧ d.output = abiRow (rowView s b (cdw s 4)) := by
  unfold rowSelector at sel
  have preserved := Routes.view_storage image fresh fork run (by rw [sel]; decide)
  have hS := fork.shanghaiOnwards
  obtain ⟨k, g, S, M, G, ek, hk, rfl, p⟩ := entered image fresh fork run
  rw [sel] at ek
  obtain rfl : k = 228 := by rw [← ek]; decide
  have hk' : prog[228]? = some t_02c1_c228 := rfl
  obtain rfl := Option.some.inj (hk'.symm.trans hk)
  ow at p
  obtain ⟨_, _, dec, p⟩ := Edit.call (k := 94) (by decide) rfl p
  onorm at dec
  obtain ⟨_, rfl, hn⟩ := id_decode dec
  clear dec
  ow at p
  obtain ⟨_, _, lookup, p⟩ := Edit.call (k := 100) (by decide) rfl p
  obtain ⟨a, m, g, xr, yr, fe, _, rfl, row, room, flo, fhi, _⟩ :=
    rowLookup (n := 288) fork ⟨startRoom.wf, startRoom.free, startRoom.low, by norm_num⟩ hn lookup
  clear lookup
  ow at p
  obtain ⟨_, _, enc, p⟩ := Edit.call (k := 101) (by decide) rfl p
  onorm at enc
  simp only [List.set, read_snd, room.free] at enc
  have wfx : Mem.Wf (m.extend 64 32) := by
    have := room.wf
    mem_disch
  obtain ⟨st, free, bytes⟩ := encode (M := m.extend 64 32) (row.keep (by omega) fun _ _ _ => rfl)
    ⟨wfx, room.free, room.low, room.high⟩ (widths s b (cdw s 4)) enc
  rw [St.self st rfl] at p
  ow at p
  obtain ⟨_, eq, out, _⟩ := ric_return p
  cases eq
  onorm at out
  simp only [free] at out
  onorm at out
  simp only [read_snd, read_extend] at out
  have high := room.high
  have length : (2^256 + (fe + 288) - fe) % 2^256 = 288 := by omega
  simp only [Nat.reducePow] at length
  rw [length] at out
  exact ⟨hn, preserved, out.trans bytes⟩

end Blanc.Lift.FlatSafeOwner.Views
