import HeaderTrace
import EraseMove

/-!
The C removal helper saves an entry, moves its suffix using an unsigned
word calculation and only then decrements length. Resolve both transfers
at the search tick against that search's live allocation. A zero-byte
move still names the specified source and destination.
-/
namespace NativeProof.HeaderErase
open HeaderPlan (Edit plan)
open HeaderTrace (Capture)
open PlainTrace (Frame)
open PlainPlan (Row rows)
open PlainDecision (choices)
open TransferPlan (Op)
open TransferRange (Sample)
open ArenaTrace (Groups)
open Arena (State Event)
open EraseMove (window program)

-- Match the relative operands and byte count of the independently
-- generated transfer plan to the first successful search index.
abbrev Pattern (e : Edit) (r : Row) (j : Nat) (a b : Op) :=
  r.buffer = e.old ∧ r.purchases.length = e.tick ∧ e.old ≠ 0 ∧ j < e.len ∧
  a.kind = 3 ∧ a.tick = e.tick ∧ a.src = e.old ∧ a.srcOff = j*48 ∧
  a.owners.length * 24 = 48 ∧
  b.kind = 4 ∧ b.tick = e.tick ∧ b.src = e.old ∧ b.dst = e.old ∧
  b.srcOff = (j+1)*48 ∧ b.dstOff = j*48 ∧ b.owners.length * 24 = (e.len-j-1)*48

def accept (n : Nat) :=
  match plan[n]? with
  | none => false
  | some e =>
    if e.kind = 3 then
      match rows[n]?, choices[n]?, TransferPlan.plan[n]? with
      | some r, some (some j), some [a,b] => decide (Pattern e r j a b)
      | _, _, _ => false
    else true

-- Call numbers in the inventory are one-based.
def widths := (List.range plan.length).filterMap fun n => do
  let e ← plan[n]?
  guard (e.kind = 3)
  let hit ← choices[n]?
  let j ← hit
  return (n+1, (window program e.len j).bytes)

theorem inventory :
    (List.range plan.length).all accept = true ∧
    widths = [(22,96), (23,0), (24,96), (26,48), (27,48),
      (28,0), (31,0), (32,0), (33,0), (34,0)] := by decide +kernel

variable {n j k table : Nat} {e : Edit} {r : Row} {a b : Op}
  {f : Frame} {c : Capture} {es : List Event} {s : State} {data : List Sample}
  {calls : Groups} {frames : List Frame} {transfers : List (List Sample)}
  {captures : List Capture}

theorem patternAt (active : plan[n]? = some e) (erase : e.kind = 3) :
    ∃ r j a b, rows[n]? = some r ∧ choices[n]? = some (some j) ∧
      TransferPlan.plan[n]? = some [a,b] ∧ Pattern e r j a b := by
  have lt := (List.getElem?_eq_some_iff.mp active).1
  have ok := List.all_eq_true.mp inventory.1 n (List.mem_range.mpr lt)
  rw [accept, active] at ok
  simp only [erase, ↓reduceIte] at ok
  split at ok
  · rename_i row hit ops left mid right
    exact ⟨_, _, _, _, left, mid, right, of_decide_eq_true ok⟩
  · contradiction

-- Per-index coverage plus the total excludes an unreported third
-- transfer in an erasing call, even when a suffix is empty.
private theorem lengths {xs : List (List Op)} {ys : List (List Sample)}
    (len : xs.length = ys.length)
    (le : ∀ (i : Nat) (ps : List Op) (vs : List Sample), xs[i]? = some ps → ys[i]? = some vs → ps.length ≤ vs.length) :
    xs.flatten.length < ys.flatten.length ∨ xs.map List.length = ys.map List.length := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact Or.inr rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have h := le 0 x y rfl rfl
      have tail := ih (ys := ys) (Nat.succ.inj len) (fun i => le (i+1))
      simp only [List.flatten_cons, List.length_append, List.map_cons]
      rcases tail with lt | eq
      · exact Or.inl (by omega)
      · by_cases same : x.length = y.length
        · exact Or.inr (by rw [same, eq])
        · have size := congrArg List.sum eq
          rw [List.length_flatten, List.length_flatten]
          exact Or.inl (by omega)

theorem lengths_match (moves : TransferTrace.Verified calls transfers) :
    TransferPlan.plan.map List.length = transfers.map List.length := by
  have same := TransferPlan.totals.1.trans moves.groups.symm
  have dom : ∀ (i : Nat) (ops : List Op) (data : List Sample),
      TransferPlan.plan[i]? = some ops → transfers[i]? = some data →
        ops.length ≤ data.length := by
    intro i ops data atOps atData
    apply Classical.byContradiction
    intro longer
    have lt : data.length < ops.length := by omega
    obtain ⟨_, other, _, _, _, got, seen, _⟩ :=
      moves.each i data.length ops _ atOps (List.getElem?_eq_getElem lt)
    rw [atData, Option.some.injEq] at got
    subst other
    simp at seen
  exact (lengths same dom).resolve_left (by rw [TransferPlan.totals.2.1, moves.total]; decide)

private theorem reached (moves : TransferTrace.Verified calls transfers)
    {ops : List Op} (atOps : TransferPlan.plan[n]? = some ops)
    (atEvents : calls[n]? = some es) (atData : transfers[n]? = some data)
    (atOp : ops[k]? = some a)
    (ran : Arena.run Arena.empty (TransferTrace.historyTo calls n es a.tick) = some s) :
    ∃ x, data[k]? = some x ∧ TransferRange.Safe s a x := by
  obtain ⟨events, values, x, mid, ev, vs, seen, used⟩ := moves.each n k _ _ atOps atOp
  rw [atEvents, Option.some.injEq] at ev
  rw [atData, Option.some.injEq] at vs
  subst events values
  have tick := used.safe.checked.2.1
  have step := used.ran
  rw [tick, ran, Option.some.injEq] at step
  subst mid
  exact ⟨x, seen, used.safe⟩

private theorem address {id off p width : Nat} (ok : Arena.Good s)
    (header : PlainTrace.Header s r f) (live : r.buffer ≠ 0)
    (serial : id = r.buffer) (port : TransferRange.Port s id off p width) :
    p = f.selected.ptr + off := by
  have assigned := header.2.2.2.2.2
  rw [if_neg live] at assigned
  obtain ⟨x, here, owner, base, _⟩ := assigned
  have side := port.2.2.2.2
  rw [if_neg (show id ≠ 0 by rwa [serial])] at side
  obtain ⟨y, there, name, place, _⟩ := side
  have same : x = y := by
    apply Classical.byContradiction
    intro ne
    exact (ok.separate x here y there ne).1 (owner.trans (name.trans serial).symm)
  subst y
  exact place.trans (congrArg (· + off) base)

def Agrees (table : Nat) (e : Edit) (j : Nat) (f : Frame) (c : Capture)
    (saved moved : Sample) : Prop :=
  let w := window program e.len j
  program.guard.reject j e.len = false ∧ f.selected.addr = table+e.slot*24 ∧
  saved.kind = 3 ∧ saved.tick = e.tick ∧ saved.width = 48 ∧
  saved.src = f.selected.ptr + program.saved.resolve j * 48 ∧
  moved.kind = 4 ∧ moved.tick = e.tick ∧ moved.width = w.bytes ∧
  moved.src = f.selected.ptr + w.src * 48 ∧ moved.dst = f.selected.ptr + w.dst * 48 ∧
  c.writes = [⟨3, e.tick, 2, f.selected.addr+8, w.live, 0⟩] ∧
  (moved.width = 0 ↔ j+1 = e.len) ∧
  (moved.width = 0 → ∀ m, TransferBytes.move m moved.dst moved.src moved.width = m)

theorem one {saved moved : Sample} (ok : Arena.Good s)
    (valid : e.valid = true) (erase : e.kind = 3) (pattern : Pattern e r j a b)
    (header : PlainTrace.Header s r f) (row : HeaderTrace.Matches table e k es f data c)
    (save : TransferRange.Safe s a saved) (move : TransferRange.Safe s b moved) :
    Agrees table e j f c saved moved := by
  obtain ⟨buffer, _, allocated, hit, ak, atick, aid, aoff, aw,
    bk, btick, bid, did, boff, doff, bw⟩ := pattern
  have live : r.buffer ≠ 0 := by rwa [buffer]
  have fromEntry := address ok header live (aid.trans buffer.symm) save.checked.2.2.2.2.1
  have fromTail := address ok header live (bid.trans buffer.symm) move.checked.2.2.2.2.1
  have toEntry := address ok header live (did.trans buffer.symm) move.checked.2.2.2.2.2.1
  simp only [Edit.valid, decide_eq_true_eq] at valid
  obtain ⟨_, room, small, _, _, fresh, _⟩ := valid
  have budget : e.len ≤ WideReserve.slots 48 :=
    Nat.le_trans room (Nat.le_trans small (by decide))
  have declined : e.fresh = 0 := by omega
  obtain ⟨_, _, _, _, _, addr, _, _, _, _, stores, _⟩ := row
  simp only [HeaderTrace.expected, erase, Edit.ready, declined, ↓reduceIte] at stores
  have width := move.size.trans bw
  have accepted : program.guard.reject j e.len = false := decide_eq_false (by omega : ¬j ≥ e.len)
  unfold Agrees
  rw [EraseMove.exactWindow _ _ budget hit]
  rw [aoff] at fromEntry
  rw [boff] at fromTail
  rw [doff] at toEntry
  exact ⟨accepted, addr, save.checked.1.trans ak, save.checked.2.1.trans atick, save.size.trans aw,
    fromEntry, move.checked.1.trans bk, move.checked.2.1.trans btick, width, fromTail, toEntry,
    stores, by omega, move.empty⟩

def Verified (table : Nat) (calls : Groups) (frames : List Frame)
    (transfers : List (List Sample)) (captures : List Capture) : Prop :=
  ∀ (n : Nat) (e : Edit), plan[n]? = some e → e.kind = 3 →
    ∃ j es f c saved moved s, choices[n]? = some (some j) ∧
      calls[n]? = some es ∧ frames[n]? = some f ∧ captures[n]? = some c ∧
      transfers[n]? = some [saved,moved] ∧
      Arena.run Arena.empty (TransferTrace.historyTo calls n es e.tick) = some s ∧
      Arena.Good s ∧ Agrees table e j f c saved moved

theorem verify (headers : HeaderTrace.Verified table calls frames transfers captures)
    (moves : TransferTrace.Verified calls transfers)
    (searches : PlainTrace.check Arena.empty rows calls frames = true) :
    Verified table calls frames transfers captures := by
  intro n e active erase
  obtain ⟨r, j, a, b, atRow, atHit, ops, shape⟩ := patternAt active erase
  obtain ⟨k, es, f, data, c, _, events, atFrame, atData, atCapture, matchRow, _⟩ :=
    headers n e active
  obtain ⟨events', f', mid, h1, h2, _, ran, good, seen⟩ := PlainTrace.reached Arena.initial searches atRow
  rw [events, Option.some.injEq] at h1
  rw [atFrame, Option.some.injEq] at h2
  subst events' f'
  rw [shape.2.1] at ran
  have tickA : a.tick = e.tick := shape.2.2.2.2.2.1
  have tickB : b.tick = e.tick := shape.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨saved, first, save⟩ := reached moves ops events atData (k := 0) (a := a) rfl
    (s := mid) (by rw [tickA]; exact ran)
  obtain ⟨moved, second, move⟩ := reached moves ops events atData (k := 1) (a := b) rfl
    (s := mid) (by rw [tickB]; exact ran)
  have eq := congrArg (fun xs => xs[n]?) (lengths_match moves)
  simp only [List.getElem?_map, ops, atData, Option.map_some, Option.some.injEq] at eq
  have same : data = [saved,moved] := by
    cases data with
    | nil => contradiction
    | cons x rest =>
      cases rest with
      | nil => contradiction
      | cons y more =>
        simp only [List.length_cons, List.length_nil, Nat.succ.injEq] at eq
        cases List.eq_nil_of_length_eq_zero eq.symm
        cases Option.some.inj first
        cases Option.some.inj second
        rfl
  have valid := List.all_eq_true.mp HeaderPlan.growth.1 e (List.mem_of_getElem? active)
  exact ⟨j, es, f, c, saved, moved, mid, atHit, events, atFrame, atCapture, same ▸ atData, ran, good,
    one good valid erase shape seen.2.2.2.1 matchRow save move⟩

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``patternAt
  checkNativeProofAxioms ``lengths_match
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``verify

end NativeProof.HeaderErase
