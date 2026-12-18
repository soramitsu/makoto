import HeaderExecution
import HeaderErase

/-!
A grow with an existing bucket has a short interval after the old
allocation has been released and before the pointer is updated. Resolve
both lifetimes at the copy and prove exact adjacency in the interpreter's
step list. The only intervening step is the capacity store.
-/
namespace NativeProof.HeaderHandoff
open HeaderPlan (Edit plan)
open HeaderTrace (Capture)
open HeaderMerge (Step Action inject schedule)
open TransferRange (Sample)
open TransferPlan (Op)
open PlainTrace (Frame)
open Arena (Event Block State)
open ArenaTrace (Groups)

variable {n table i k : Nat} {e : Edit} {es : List Event} {f : Frame} {c : Capture}
  {a b : Op} {copy add : Sample} {data : List Sample}
  {calls : Groups} {fs : List Frame} {ts : List (List Sample)} {cs : List Capture}
  {stop : List Event} {fields : List (List ArenaFields.Sample)}

-- Expand the three ordered writes, including the tie between the first
-- and second. The third occurs after exactly one further base action.
private theorem place (base : List Action) (t : Nat) (p q r : Nat × Nat) :
    inject [(t,p),(t,q),(t+1,r)] base =
      (base.take t).map Step.action ++
        .write p :: .write q :: (((base.drop t).take 1).map Step.action ++
          .write r :: ((base.drop t).drop 1).map Step.action) := by
  let expanded (x y : Nat) :=
    (base.take t).map Step.action ++
      .write p :: (((base.drop t).take x).map Step.action ++
        .write q :: ((((base.drop t).drop x).take y).map Step.action ++
          .write r :: (((base.drop t).drop x).drop y).map Step.action))
  have eq : inject [(t,p),(t,q),(t+1,r)] base = expanded (t-t) (t+1-t) := rfl
  rw [eq, Nat.sub_self, Nat.add_sub_cancel_left]
  simp [expanded]

theorem adjacent (before after : List Action) (x y z : Action) (p q r : Nat × Nat)
    (time : before.length + 2 = n) :
    inject [(n,p),(n,q),(n+1,r)] (before ++ x :: y :: z :: after) =
      before.map Step.action ++
        .action x :: .action y :: .write p :: .write q :: .action z :: .write r ::
        after.map Step.action := by
  have size : (before ++ [x,y]).length = n := by simpa using time
  have split : before ++ x :: y :: z :: after = (before ++ [x,y]) ++ z :: after := by
    simp
  rw [place, split, List.take_left' size, List.drop_left' size]
  simp

theorem sequence {grant free : Event} {p q r : Nat × Nat}
    (first : es[n]? = some grant) (second : es[n+1]? = some free)
    (left : copy.tick = n+1) (right : add.tick = n+2) :
    inject [(n+3,p),(n+3,q),(n+4,r)] (schedule 0 es [copy,add]) =
      ((es.take n).map Action.event).map Step.action ++
      .action (.event grant) :: .action (.transfer copy) :: .action (.event free) ::
      .write p :: .write q :: .action (.transfer add) :: .write r ::
      ((es.drop (n+2)).map Action.event).map Step.action := by
  obtain ⟨lt, atGrant⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨later, atFree⟩ := List.getElem?_eq_some_iff.mp second
  have base : schedule 0 es [copy,add] =
      (es.take (n+1)).map Action.event ++
        .transfer copy :: .event free :: .transfer add :: (es.drop (n+2)).map Action.event := by
    rw [schedule, schedule, schedule, left, right, Nat.sub_zero,
      show n+2-(n+1) = 1 by omega, List.drop_eq_getElem_cons later, atFree]
    rfl
  have size : ((es.take (n+1)).map Action.event).length + 2 = n+3 := by
    rw [List.length_map, List.length_take_of_le lt]
  rw [base, adjacent _ _ _ _ _ _ _ _ size, List.take_succ_eq_append_getElem lt, atGrant]
  simp

abbrev Pattern (e : Edit) (a b : Op) :=
  e.kind = 2 ∧ e.len = e.cap ∧ e.len > 0 ∧ e.capacity = e.cap * 2 ∧ e.old ≠ e.fresh ∧
  a.kind = 0 ∧ a.tick = e.tick+1 ∧ a.src = e.old ∧ a.srcOff = 0 ∧
  a.dst = e.fresh ∧ a.dstOff = 0 ∧ a.owners.length * 24 = e.len*48 ∧
  b.kind = 1 ∧ b.tick = e.tick+2 ∧ b.dst = e.fresh ∧
  b.dstOff = e.len*48 ∧ b.owners.length * 24 = 48

def accept (i : Nat) :=
  match plan[i]? with
  | none => false
  | some e =>
    if e.old ≠ 0 ∧ e.fresh ≠ 0 then
      match TransferPlan.plan[i]? with
      | some [a,b] => decide (Pattern e a b)
      | _ => false
    else true

def indices := (List.range plan.length).filterMap fun i => do
  let e ← plan[i]?
  guard (e.old ≠ 0 ∧ e.fresh ≠ 0)
  return i+1

theorem inventory :
    (List.range plan.length).all accept = true ∧ indices = [10,12,15] := by decide +kernel

theorem patternAt (active : plan[i]? = some e) (old : e.old ≠ 0) (fresh : e.fresh ≠ 0) :
    ∃ a b, TransferPlan.plan[i]? = some [a,b] ∧ Pattern e a b := by
  have lt := (List.getElem?_eq_some_iff.mp active).1
  have ok := List.all_eq_true.mp inventory.1 i (List.mem_range.mpr lt)
  rw [accept, active] at ok
  simp only [if_pos (show e.old ≠ 0 ∧ e.fresh ≠ 0 from ⟨old,fresh⟩)] at ok
  split at ok
  · rename_i x y ops
    exact ⟨_, _, ops, of_decide_eq_true ok⟩
  · contradiction

variable {s t : State} {old new : Block}

private theorem next {ev : Event} (found : es[n]? = some ev) :
    Arena.run Arena.empty (TransferTrace.historyTo calls i es (n+1)) =
      (Arena.run Arena.empty (TransferTrace.historyTo calls i es n)).bind
        (fun u => Arena.step u ev) := by
  obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp found
  rw [TransferTrace.historyTo, TransferTrace.historyTo, List.take_succ_eq_append_getElem lt,
    hit, ← List.append_assoc, Arena.append]
  simp [Arena.run]

-- The release must consume exactly the old live block. The new grant
-- remains live when the second transfer is performed.
theorem lifetimes (together : Arena.Good s) (different : old.serial ≠ new.serial)
    (grant : es[n]? = some (.grant new)) (free : es[n+1]? = some (.free old))
    (before : Arena.run Arena.empty (TransferTrace.historyTo calls i es (n+1)) = some s)
    (after : Arena.run Arena.empty (TransferTrace.historyTo calls i es (n+2)) = some t) :
    old ∈ s.live ∧ new ∈ s.live ∧ Arena.Apart old new ∧
      ArenaLifetime.Retired t old.serial ∧ new ∈ t.live := by
  rw [next free, before, Option.bind_some] at after
  have gone := ArenaLifetime.released together after
  rw [next grant, Option.bind_eq_some_iff] at before
  obtain ⟨prior, _, start⟩ := before
  have active : new ∈ s.live := by
    simp only [Arena.step] at start
    split at start
    · cases Option.some.inj start
      exact List.mem_cons_self ..
    · contradiction
  have ne : old ≠ new := fun h => different (congrArg Block.serial h)
  simp only [Arena.step] at after
  split at after
  · rename_i priorLive
    cases Option.some.inj after
    exact ⟨priorLive, active, (together.separate old priorLive new active ne).2,
      gone, together.once.mem_erase_iff.mpr ⟨Ne.symm ne, active⟩⟩
  · contradiction

private theorem address {id off addr width : Nat} (ok : Arena.Good s) (live : old ∈ s.live)
    (name : id = old.serial) (port : TransferRange.Port s id off addr width) :
    addr = old.base + off := by
  have pos : id ≠ 0 := by rw [name]; exact Nat.ne_of_gt (ok.checked old live).2.1
  have side := port.2.2.2.2
  rw [if_neg pos] at side
  obtain ⟨b, active, serial, eq, _⟩ := side
  have same : b = old := by
    apply Classical.byContradiction
    intro ne
    exact (ok.separate b active old live ne).1 (serial.trans name)
  rwa [same] at eq

def priorBlock (e : Edit) (f : Frame) : Block := ⟨e.old, f.selected.ptr, 48*e.cap⟩
def nextBlock (e : Edit) (p : Nat) : Block := ⟨e.fresh, p, 48*e.capacity⟩

def Agrees (table : Nat) (e : Edit) (es : List Event) (f : Frame) (c : Capture)
    (copy add : Sample) (p : Nat) (s t : State) : Prop :=
  let h := table + e.slot*24
  let released := priorBlock e f
  let granted := nextBlock e p
  f.selected.addr = h ∧ c.before[e.slot]? = some ⟨f.selected.ptr, e.len, e.cap⟩ ∧
  e.len = e.cap ∧ e.len > 0 ∧ e.capacity = e.cap * 2 ∧
  released ∈ s.live ∧ granted ∈ s.live ∧ Arena.Apart released granted ∧
  ArenaLifetime.Retired t e.old ∧ granted ∈ t.live ∧
  copy.kind = 0 ∧ copy.tick = e.tick+1 ∧ copy.src = f.selected.ptr ∧
  copy.dst = p ∧ copy.width = e.len*48 ∧
  add.kind = 1 ∧ add.tick = e.tick+2 ∧ add.dst = p + e.len*48 ∧ add.width = 48 ∧
  inject c.items (schedule 0 es [copy,add]) =
    ((es.take e.tick).map Action.event).map Step.action ++
    .action (.event (.grant granted)) :: .action (.transfer copy) ::
    .action (.event (.free released)) :: .write (h+16, e.capacity) :: .write (h, p) ::
    .action (.transfer add) :: .write (h+8, e.len+1) ::
    ((es.drop (e.tick+2)).map Action.event).map Step.action

theorem one (prior : e.old ≠ 0) (fresh : e.fresh ≠ 0) (shape : Pattern e a b)
    (row : HeaderTrace.Matches table e k es f [copy,add] c)
    (left : TransferTrace.Reached calls i es a copy s)
    (right : TransferTrace.Reached calls i es b add t) :
    ∃ p, Agrees table e es f c copy add p s t := by
  obtain ⟨kind, full, positive, doubled, diff, ak, atick, aid, ao, ad, ado, aw,
    bk, btick, bd, bdo, bw⟩ := shape
  obtain ⟨_, _, _, _, _, slot, image, _, _, alloc, stores, _⟩ := row
  simp only [HeaderTrace.Allocation, if_neg fresh] at alloc
  let p := (HeaderTrace.granted e es).getD 0
  have grant : es[e.tick]? = some (.grant (nextBlock e p)) := alloc.1
  have free : es[e.tick+1]? = some (.free (priorBlock e f)) := alloc.2 prior
  have installed : HeaderTrace.granted e es = some p := by
    rw [HeaderTrace.granted, if_neg fresh, grant]
    rfl
  have l := left.safe.checked.2.1.trans atick
  have r := right.safe.checked.2.1.trans btick
  have before := left.ran
  have after := right.ran
  rw [l] at before
  rw [r] at after
  obtain ⟨active, both, apart, gone, live⟩ :=
    lifetimes left.good diff grant free before after
  have src := address left.good active aid left.safe.checked.2.2.2.2.1
  have dst := address left.good both ad left.safe.checked.2.2.2.2.2.1
  have newDst := address right.good live bd right.safe.checked.2.2.2.2.2.1
  rw [ao] at src
  rw [ado] at dst
  rw [bdo] at newDst
  refine ⟨p, slot, image, full, positive, doubled, active, both, apart, gone, live,
    left.safe.checked.1.trans ak, l, src, dst, left.safe.size.trans aw,
    right.safe.checked.1.trans bk, r, newDst, right.safe.size.trans bw, ?_⟩
  have times : c.items = [(e.tick+3, table + e.slot*24 + 16, e.capacity),
      (e.tick+3, table + e.slot*24, p), (e.tick+4, table + e.slot*24 + 8, e.len+1)] := by
    simp [Capture.items, stores, HeaderTrace.expected, installed, kind, fresh, prior,
      Edit.ready, slot, HeaderTrace.Write.item]
  rw [times]
  exact sequence grant free l r

def Verified (table : Nat) (calls : Groups) (fs : List Frame)
    (ts : List (List Sample)) (cs : List Capture) : Prop :=
  ∀ (i : Nat) (e : Edit), plan[i]? = some e → e.old ≠ 0 → e.fresh ≠ 0 →
    ∃ es f c copy add p s t, calls[i]? = some es ∧ fs[i]? = some f ∧ cs[i]? = some c ∧
      ts[i]? = some [copy,add] ∧
      Arena.run Arena.empty (TransferTrace.historyTo calls i es copy.tick) = some s ∧
      Arena.run Arena.empty (TransferTrace.historyTo calls i es add.tick) = some t ∧
      Agrees table e es f c copy add p s t

theorem verify (execution : HeaderExecution.Verified table calls stop fs ts cs fields)
    (moves : TransferTrace.Verified calls ts) : Verified table calls fs ts cs := by
  intro i e active prior fresh
  obtain ⟨a, b, ops, shape⟩ := patternAt active prior fresh
  obtain ⟨k, es, f, data, c, _, events, atFrame, atData, atCapture, row, _⟩ :=
    execution.stores i e active
  obtain ⟨events₁, data₁, copy, s, ev₁, ds₁, first, left⟩ := moves.each i 0 _ a ops rfl
  obtain ⟨events₂, data₂, add, t, ev₂, ds₂, second, right⟩ := moves.each i 1 _ b ops rfl
  rw [events, Option.some.injEq] at ev₁ ev₂
  rw [atData, Option.some.injEq] at ds₁ ds₂
  subst events₁ events₂ data₁ data₂
  have eq := congrArg (fun xs => xs[i]?) (HeaderErase.lengths_match moves)
  simp only [List.getElem?_map, ops, atData, Option.map_some, Option.some.injEq] at eq
  have same : data = [copy,add] := by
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
  subst data
  obtain ⟨p, exactSteps⟩ := one prior fresh shape row left right
  exact ⟨es, f, c, copy, add, p, s, t, events, atFrame, atCapture, atData,
    left.ran, right.ran, exactSteps⟩

run_cmd do
  checkNativeProofAxioms ``adjacent
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``patternAt
  checkNativeProofAxioms ``lifetimes
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``verify

end NativeProof.HeaderHandoff
