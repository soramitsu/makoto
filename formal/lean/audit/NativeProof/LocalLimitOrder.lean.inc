import LocalLimits
import LocalInterleave

/-!
Place each bound or capacity test immediately after its triggering
observation in the guard and descriptor stream. The site and result
travel in this stream. The operand words stay in LocalLimits.
-/
namespace NativeProof.LocalLimitOrder
open LocalCapacity (Probe)
open LocalInterleave (Order Mark schedule)

abbrev Event := Nat × Nat

def target : Mark → Option Nat
  | .test 4 0 => some 28
  | .test 2 1 => some 31
  | .test 3 1 => some 32
  | .sample 41 => some 41
  | _ => none

def emit : Mark → Event
  | .sample i => (0,i)
  | .test i b => (i,b)

def mark (e : Event) : Option Mark :=
  if e.1 = 0 then some (.sample e.2)
  else if e.1 ≤ 11 then some (.test e.1 e.2)
  else none

def project (t : Probe) : Event := (t.1,t.2.2.2)
def base (es : List Event) := es.filterMap mark
def limits (es : List Event) := es.filter (fun e => (mark e).isNone)

-- Refuse missing, leftover or wrongly labelled tests. No caller or
-- observer guard can be reinterpreted as a generated bounds test.
def weave : Order → List Probe → Option (List Event)
  | [], [] => some []
  | [], _::_ => none
  | m::ms, ts =>
    if mark (emit m) = some m then
      match target m with
      | none => (weave ms ts).map (emit m :: ·)
      | some i =>
        match ts with
        | [] => none
        | t::tail =>
          if t.1 = i ∧ t.2.2.2 ≤ 1 ∧ mark (project t) = none then
            (weave ms tail).map (emit m :: project t :: ·)
          else none
    else none

-- The interleaving has two lossless projections at the level of
-- sites and decisions. Its length includes every occurrence of a
-- repeated destructor even when two tests share an allocation tick.
theorem faithful {ms : Order} {ts : List Probe} {es : List Event}
    (ok : weave ms ts = some es) :
    base es = ms ∧ limits es = ts.map project ∧
    ts.map Prod.fst = ms.filterMap target ∧ es.length = ms.length + ts.length := by
  induction ms generalizing ts es with
  | nil =>
    cases ts with
    | nil =>
      cases ok
      exact ⟨rfl,rfl,rfl,rfl⟩
    | cons => contradiction
  | cons m ms ih =>
    by_cases valid : mark (emit m) = some m
    · cases selected : target m with
      | none =>
        simp only [weave, if_pos valid, selected, Option.map_eq_some_iff] at ok
        obtain ⟨tail, done, rfl⟩ := ok
        obtain ⟨b,l,t,n⟩ := ih done
        unfold base limits at *
        simp [valid, selected, b, l, t, n, Nat.succ_add]
      | some i =>
        cases ts with
        | nil => simp [weave, valid, selected] at ok
        | cons t ts =>
          simp only [weave, if_pos valid, selected] at ok
          split at ok
          next matchesSite =>
            obtain ⟨site,_,tag⟩ := matchesSite
            obtain ⟨tail, done, rfl⟩ := Option.map_eq_some_iff.mp ok
            obtain ⟨b,l,c,n⟩ := ih done
            refine ⟨?_,?_,?_,?_⟩
            · unfold base at *
              simp [valid, tag, b]
            · unfold limits at *
              simp [valid, tag, l]
            · simp [site, selected, c]
            · simp only [List.length_cons]
              omega
          next => contradiction
    · simp [weave, valid] at ok

def align (os : Option Order) (ts : List Probe) :=
  os.bind fun ms => weave ms ts

def check (rows : List (List Event)) (tests : List (List Probe)) :=
  decide (tests.length = schedule.length ∧ rows.map some = List.zipWith align schedule tests)

private theorem recover {rows : List (List Event)} {tests : List (List Probe)}
    {orders : List (Option Order)} (len : tests.length = orders.length)
    (ok : rows.map some = List.zipWith align orders tests) :
    (rows.map base).map some = orders ∧ rows.map limits = tests.map (List.map project) ∧
    tests.flatten.map Prod.fst = (orders.filterMap id).flatten.filterMap target ∧
    rows.flatten.length = (orders.filterMap id).flatten.length + tests.flatten.length := by
  induction orders generalizing rows tests with
  | nil =>
    simp at len ok
    subst tests rows
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons o os ih =>
    cases tests with
    | nil => simp at len
    | cons ts tests =>
      cases rows with
      | nil => simp at ok
      | cons es rows =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at ok
        obtain ⟨b,l,c,n⟩ := ih len ok.2
        cases o with
        | none => cases ok.1
        | some ms =>
          have done : weave ms ts = some es := ok.1.symm
          obtain ⟨row, testsRow, sites, size⟩ := faithful done
          simp only [List.map_cons, row, b, testsRow, l, List.flatten_cons,
            List.map_append, sites, c, List.filterMap_cons, id_eq, List.filterMap_append,
            List.length_append, n, size, true_and]
          omega

def triggers := (schedule.filterMap id).flatten.filterMap target

theorem coverage :
    (schedule.filterMap id).flatten.length = 810 ∧ triggers.length = 92 ∧
    triggers.count 28 = 10 ∧ triggers.count 31 = 6 ∧
    triggers.count 32 = 10 ∧ triggers.count 41 = 66 := by decide +kernel

structure Verified (rows : List (List Event)) (tests : List (List Probe)) : Prop where
  original : (rows.map base).map some = schedule
  tested : rows.map limits = tests.map (List.map project)
  sites : tests.flatten.map Prod.fst = triggers
  count : rows.flatten.length = 902 ∧ tests.flatten.length = 92

theorem verify {rows : List (List Event)} {tests : List (List Probe)}
    (checked : check rows tests = true) : Verified rows tests := by
  obtain ⟨len, ok⟩ := of_decide_eq_true checked
  obtain ⟨b,l,c,n⟩ := recover len ok
  have total : tests.flatten.length = 92 := by
    rw [← List.length_map (f := Prod.fst), c]
    exact coverage.2.1
  exact ⟨b, l, c, by rw [n, coverage.1, total], total⟩

theorem controls :
    let ms : Order := [.test 2 1, .sample 9, .sample 41]
    let ts : List Probe := [(31,0,3,1), (41,2,0,0)]
    let good := [(2,1),(31,1),(0,9),(0,41),(41,0)]
    let late := [(2,1),(0,9),(31,1),(0,41),(41,0)]
    weave ms ts = some good ∧ base late = base good ∧ limits late = limits good ∧
    weave ms ts ≠ some late ∧ weave ms ts.reverse = none ∧
    weave ms (ts.take 1) = none ∧ weave ms (ts ++ ts) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.LocalLimitOrder
