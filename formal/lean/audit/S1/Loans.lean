import Soundness
import Values

/-! Reference arguments of a rules-2 call. The caller has already evaluated
    by-value arguments, moved their operands and checked type conversions. -/
namespace Makoto.S1.Loans

structure Loan where
  formal : Nat
  place : Place
  exclusive : Bool
  asSlice : Bool := false

private def apartIndex (s : Frame) (i l h : Nat) : Bool :=
  match index s i, index s l, index s h with
  | some n, some lo, some hi => n < lo || hi ≤ n
  | _, _, _ => false

-- Compare at the first differing projection (04 §9.3). Prefixes overlap.
-- Two syntactically different index slots can denote the same position.
def separate (s : Frame) : List Proj → List Proj → Bool
  | .field i :: ps, .field j :: qs | .variant i :: ps, .variant j :: qs =>
    i != j || separate s ps qs
  | .deref :: ps, .deref :: qs => separate s ps qs
  | .index i :: ps, .index j :: qs =>
    if i = j then separate s ps qs else
      match index s i, index s j with
      | some x, some y => x != y
      | _, _ => false
  | .index i :: _, [.range l h] | [.range l h], .index i :: _ => apartIndex s i l h
  | [.range a b], [.range c d] =>
    if a = c ∧ b = d then false else
      match index s a, index s b, index s c, index s d with
      | some l, some h, some i, some j => l == h || i == j || h ≤ i || j ≤ l
      | _, _, _, _ => false
  | _, _ => false

def apart (s : Frame) (a b : Loan) : Bool :=
  (!a.exclusive && !b.exclusive) || a.place.root != b.place.root ||
    separate s a.place.path b.place.path

def pairs (s : Frame) : List Loan → Bool
  | [] => true
  | l :: ls => ls.all (apart s l) && pairs s ls

def protectedSlot (loans : List Loan) (i : Nat) : Prop :=
  ∀ l ∈ loans, l.exclusive = true → i ≠ l.place.root

-- Index slots are immutable throughout all write-backs.
def stable (loans : List Loan) : Bool :=
  let safe := fun i => loans.all fun l => !l.exclusive || i != l.place.root
  loans.all fun l => l.place.path.all fun
    | .index i => safe i
    | .range l h => safe l && safe h
    | _ => true

def read (s : Frame) (l : Loan) : Option Value := do
  let v ← readView s l.place
  guard (!l.exclusive || (v.replace v.value).isSome)
  if l.asSlice then return .array (← v.value.elems)
  return v.value

private def bindAll (s seed : Frame) : List Loan → Option Frame
  | [] => some seed
  | l :: ls => do
    let x ← read s l
    let t ← bindAll s seed ls
    return setSlot t l.formal (some x)

def snapshot (s seed : Frame) (loans : List Loan) : Option Frame :=
  if (loans.map Loan.formal).Nodup ∧ pairs s loans = true ∧ stable loans = true then
    bindAll s seed loans
  else none

private theorem bound {s seed entry : Frame} {ls : List Loan}
    (distinct : (ls.map Loan.formal).Nodup) (ok : bindAll s seed ls = some entry) :
    ∀ l ∈ ls, ∃ x, read s l = some x ∧ entry l.formal = some x := by
  induction ls generalizing entry with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨x, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t, right, saved⟩ := Option.bind_eq_some_iff.mp rest
    cases saved
    intro l member
    rcases List.mem_cons.mp member with rfl | lt
    · exact ⟨_, left, if_pos rfl⟩
    · have ne : l.formal ≠ a.formal :=
        fun eq => distinct.1 (List.mem_map.mpr ⟨l, lt, eq⟩)
      obtain ⟨y, old, val⟩ := ih distinct.2 right l lt
      exact ⟨y, old, (slot_frame _ _ ne).trans val⟩

theorem snapshot_reads {s seed entry : Frame} {ls : List Loan}
    (ok : snapshot s seed ls = some entry) :
    pairs s ls = true ∧ stable ls = true ∧
    ∀ l ∈ ls, ∃ x, read s l = some x ∧ entry l.formal = some x := by
  unfold snapshot at ok
  split at ok
  · rename_i h
    exact ⟨h.2.1, h.2.2, bound h.1 ok⟩
  · contradiction

-- A whole Vec lent as a slice retains its capacity. A terminal range is
-- restored through the checked splice in Values.window.
private def output (s : Frame) (l : Loan) (x : Value) : Option Value := do
  if !l.asSlice then return x
  let .array ys := x | none
  let v ← view s l.place
  let xs ← v.value.elems
  guard (xs.length == ys.length)
  match v.value with
  | .array _ => some (.array ys)
  | .vector _ cap => some (.vector ys cap)
  | _ => none

def write (s : Frame) (l : Loan) (x : Value) : Option Frame :=
  (output s l x).bind (assign s l.place)

-- No replacement closure is saved at call entry. Its old root could
-- overwrite a previous disjoint modification of the very same object.
def restore (out : Frame) : List Loan → Frame → Option Frame
  | [], s => some s
  | l :: ls, s =>
    if l.exclusive then do
      let x ← out l.formal
      let t ← write s l x
      restore out ls t
    else restore out ls s

private theorem write_frame {s t : Frame} {l : Loan} {x : Value} {i : Nat}
    (done : write s l x = some t) (ne : i ≠ l.place.root) : t i = s i := by
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp done
  exact assign_frame ok ne

theorem restore_frame {out s t : Frame} {loans : List Loan}
    (done : restore out loans s = some t) {i : Nat} (safe : protectedSlot loans i) :
    t i = s i := by
  induction loans generalizing s with
  | nil => cases done; rfl
  | cons l ls ih =>
    have keep : protectedSlot ls i := fun a h => safe a (List.mem_cons_of_mem _ h)
    cases ex : l.exclusive with
    | false => exact ih (by simpa [restore, ex] using done) keep
    | true =>
      simp only [restore, ex, if_true] at done
      obtain ⟨x, _, done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u, ok, done⟩ := Option.bind_eq_some_iff.mp done
      exact (ih done keep).trans (write_frame ok (safe l List.mem_cons_self ex))

structure Site where
  id : Nat
  seed : Frame → Frame
  loans : List Loan
  dst : Option Nat
  fault : Fault

-- Reject a reused result slot. All assigned roots and every index slot
-- have values at snapshot time, so a fresh destination cannot alias them.
def Site.enter (site : Site) : Option Frame → Option Frame
  | none => none
  | some s =>
    if site.dst.all (fun i => (s i).isNone) then snapshot s (site.seed s) site.loans
    else none

def Site.resume (site : Site) (caller out : Option Frame) (v : Value) : Option Frame := do
  let t ← restore (← out) site.loans (← caller)
  match site.dst with
  | none => some t
  | some i => some (setSlot t i (some v))

def Preserved (site : Site) (s t : Frame) : Prop :=
  ∀ i, site.dst ≠ some i → protectedSlot site.loans i → t i = s i

theorem resume_frame {site : Site} {s t : Frame} {out : Option Frame} {v : Value}
    (done : site.resume (some s) out v = some t) : Preserved site s t := by
  intro i notDst untouched
  cases out with
  | none => contradiction
  | some w =>
    cases h : restore w site.loans s with
    | none => simp [Site.resume, h] at done
    | some u =>
      have keep := restore_frame h untouched
      cases d : site.dst with
      | none => simp [Site.resume, h, d] at done; exact done ▸ keep
      | some j =>
        have ne : i ≠ j := fun eq => notDst (eq ▸ d)
        simp [Site.resume, h, d] at done
        rw [← done, slot_frame _ _ ne, keep]

private def requireFrame (id : Fault) (ok : Option Frame → Bool) : Op (Option Frame) where
  run s x := (if ok s then .ok s else .error id : Except Fault (Option Frame)) = x
  domain s := ok s = true
  post s t := t = s
  valid := by
    intro s h
    simp [h]

-- Code.call uses total entry and resume maps. Both fallible conversions
-- are checked instructions, including the write-backs following return.
def Site.code (site : Site) : Code (Option Frame) Value :=
  .seq (.act (requireFrame site.fault fun s => (site.enter s).isSome))
    (.seq (.call site.id site.enter site.resume)
      (.act (requireFrame site.fault Option.isSome)))

variable {p : Program (Option Frame) Value} {caller : Nat × Option Frame}
  {site : Site} {s : Frame} {Q : Frame → Prop}

def Goals (p : Program (Option Frame) Value) (caller : Nat × Option Frame)
    (site : Site) (s : Frame) (Q : Frame → Prop) : Prop :=
  ∃ entry, site.enter (some s) = some entry ∧
    (p.lookup site.id).pre (some entry) ∧
    ((p.lookup caller.1).total = true →
      (p.lookup site.id).total = true ∧ p.order.less (site.id, some entry) caller) ∧
    ∀ out v, (p.lookup site.id).post (some entry) out v →
      ∃ t, site.resume (some s) out v = some t ∧ Q t

theorem wp_call (h : Goals p caller site s Q) :
    wp p caller site.code (fun u x =>
      ∃ t, u = some t ∧ x = .next ∧ Q t ∧ Preserved site s t) (some s) := by
  obtain ⟨entry, enter, pre, decreasing, rest⟩ := h
  refine ⟨show (site.enter (some s)).isSome = true by rw [enter]; rfl, ?_⟩
  rintro _ rfl
  change wp p caller (.seq (.call site.id site.enter site.resume) _) _ (some s)
  rw [wp, wp, enter]
  refine ⟨pre, decreasing, ?_⟩
  intro out v post
  obtain ⟨t, done, good⟩ := rest out v post
  rw [done]
  refine ⟨rfl, ?_⟩
  rintro _ rfl
  exact ⟨t, rfl, rfl, good, resume_frame done⟩

theorem call_sound (all : AllGoals p) (h : Goals p caller site s Q)
    {u : Option Frame} {x : Flow Value} {g : Prop}
    (run : Run p site.code (some s) u x g) :
    g ∧ (x = .cut ∨ ∃ t, u = some t ∧ x = .next ∧ Q t ∧ Preserved site s t) := by
  have ok := run_safe all run caller _ (wp_call h)
  refine ⟨ok.1, ?_⟩
  cases x <;> first | exact Or.inr ok.2 | exact Or.inl rfl | exact False.elim ok.2

-- The indices in a terminal range name checked slots. The mathematical
-- endpoints are explicit here to state the two-write theorem pointwise.
structure Range where
  start : Nat
  stop : Nat
  lo : Nat
  hi : Nat

def Range.loan (a : Range) (root formal : Nat) : Loan :=
  ⟨formal, ⟨root, [.range a.start a.stop]⟩, true, false⟩

structure Range.Valid (a : Range) (s : Frame) (root length : Nat) (ys : List Value) : Prop where
  startFixed : a.start ≠ root
  stopFixed : a.stop ≠ root
  left : index s a.start = some a.lo
  right : index s a.stop = some a.hi
  ordered : a.lo ≤ a.hi
  valid : a.hi ≤ length
  size : ys.length = a.hi - a.lo

def Range.contains (a : Range) (i : Nat) : Prop := a.lo ≤ i ∧ i < a.hi

def Range.put (a : Range) (xs ys : List Value) :=
  xs.take a.lo ++ ys ++ xs.drop a.hi

def Range.Disjoint (a b : Range) : Prop :=
  a.lo = a.hi ∨ b.lo = b.hi ∨ a.hi ≤ b.lo ∨ b.hi ≤ a.lo

variable {a b : Range} {root i j : Nat} {xs ys zs : List Value}

theorem disjoint {len : Nat} (ha : a.Valid s root len ys) (hb : b.Valid s root len zs)
    (h : apart s (a.loan root i) (b.loan root j) = true) : a.Disjoint b := by
  simp [apart, Range.loan, separate, ha.left, ha.right, hb.left, hb.right] at h
  unfold Range.Disjoint
  grind

private theorem index_set {i : Nat} (ne : i ≠ root) (v : Value) :
    index (setSlot s root (some v)) i = index s i := by
  simp [index, setSlot, ne]

private theorem Range.Valid.again {len len' : Nat} (h : a.Valid s root len ys)
    (v : Value) (eq : len' = len) : a.Valid (setSlot s root (some v)) root len' ys :=
  ⟨h.startFixed, h.stopFixed, (index_set h.startFixed v).trans h.left,
    (index_set h.stopFixed v).trans h.right, h.ordered, eq.symm ▸ h.valid, h.size⟩

private theorem Range.Valid.write (h : a.Valid s root xs.length ys)
    (source : s root = some (.array xs)) (formal : Nat) :
    write s (a.loan root formal) (.array ys) =
      some (setSlot s root (some (.array (a.put xs ys)))) := by
  simp [Loans.write, output, Range.loan, assign, view, source, descend, h.left, h.right,
    window, guard, h.ordered, h.valid, h.size, Range.put]

private theorem Range.Valid.at_index (h : a.Valid s root xs.length ys) (k : Nat)
    (inside : a.contains k) : (a.put xs ys)[k]? = ys[k - a.lo]? := by
  have ord := h.ordered
  have bound := h.valid
  have len : (xs.take a.lo).length = a.lo := by simp; omega
  have both : (xs.take a.lo ++ ys).length = a.hi := by
    rw [List.length_append, len, h.size]
    omega
  unfold Range.contains at inside
  unfold Range.put
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), len]

private theorem Range.Valid.outside (h : a.Valid s root xs.length ys) (k : Nat)
    (outside : ¬ a.contains k) : (a.put xs ys)[k]? = xs[k]? := by
  unfold Range.contains at outside
  exact (splice_frame h.ordered h.valid h.size).2 k (by omega)

private theorem Range.Valid.length (h : a.Valid s root xs.length ys) :
    (a.put xs ys).length = xs.length := (splice_frame h.ordered h.valid h.size).1

private theorem restore_ranges {out : Frame} (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (hb : b.Valid s root xs.length zs)
    (ya : out i = some (.array ys)) (yb : out j = some (.array zs)) :
    restore out [a.loan root i, b.loan root j] s =
      some (setSlot s root (some (.array (b.put (a.put xs ys) zs)))) := by
  have later := hb.again (.array (a.put xs ys)) ha.length
  have first := ha.write source i
  have second := later.write (if_pos rfl) j
  simp [restore, show (a.loan root i).exclusive = true from rfl,
    show (b.loan root j).exclusive = true from rfl,
    show (a.loan root i).formal = i from rfl, show (b.loan root j).formal = j from rfl,
    ya, yb, first, second]
  funext k
  by_cases h : k = root <;> simp [setSlot, h]

theorem two_ranges {out : Frame} (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (hb : b.Valid s root xs.length zs)
    (ok : apart s (a.loan root i) (b.loan root j) = true)
    (ya : out i = some (.array ys)) (yb : out j = some (.array zs)) :
    ∃ ws : List Value,
      restore out [a.loan root i, b.loan root j] s = some (setSlot s root (some (.array ws))) ∧
      restore out [b.loan root j, a.loan root i] s = some (setSlot s root (some (.array ws))) ∧
      ws.length = xs.length ∧
      (∀ k, a.contains k → ws[k]? = ys[k - a.lo]?) ∧
      (∀ k, b.contains k → ws[k]? = zs[k - b.lo]?) ∧
      ∀ k, ¬ a.contains k → ¬ b.contains k → ws[k]? = xs[k]? := by
  have sep := disjoint ha hb ok
  have different (k : Nat) (hit : a.contains k) : ¬ b.contains k := by
    unfold Range.Disjoint at sep
    unfold Range.contains at *
    omega
  have afterA := hb.again (.array (a.put xs ys)) ha.length
  have afterB := ha.again (.array (b.put xs zs)) hb.length
  have left (k : Nat) (hit : a.contains k) :=
    (afterA.outside k (different k hit)).trans (ha.at_index k hit)
  have untouched (k : Nat) (h : ¬ a.contains k) (h' : ¬ b.contains k) :=
    (afterA.outside k h').trans (ha.outside k h)
  refine ⟨_, restore_ranges source ha hb ya yb, ?_, afterA.length.trans ha.length,
    left, afterA.at_index, untouched⟩
  rw [restore_ranges source hb ha yb ya]
  have commute : a.put (b.put xs zs) ys = b.put (a.put xs ys) zs := by
    apply List.ext_getElem?
    intro k
    by_cases hit : a.contains k
    · exact (afterB.at_index k hit).trans (left k hit).symm
    rw [afterB.outside k hit]
    by_cases hit' : b.contains k
    · exact (hb.at_index k hit').trans (afterA.at_index k hit').symm
    exact (hb.outside k hit').trans (untouched k hit hit').symm
  rw [commute]

-- Computed controls. Slots 1 and 5 are different names for the same index.
private def sample : Frame
  | 0 => some (.array [.unit, .unit, .unit, .unit])
  | 1 => some (.num .usize 0)
  | 2 => some (.num .usize 2)
  | 3 => some (.num .usize 4)
  | 4 => some (.num .usize 1)
  | 5 => some (.num .usize 0)
  | 6 => some (.shared .unit)
  | 7 => some (.vector [.unit, .unit] 8)
  | _ => none

private def blank : Frame := fun _ => none
private def first : Loan := (⟨1,2,0,2⟩ : Range).loan 0 0
private def last : Loan := (⟨2,3,2,4⟩ : Range).loan 0 1
private def probe (slot : Nat) (ex : Bool) : Loan := ⟨1, ⟨0, [.index slot]⟩, ex, false⟩
private def x : Value := .num .u8 7
private def y : Value := .num .u8 8

example : (snapshot sample blank [first, last]).isSome = true := rfl
example : snapshot sample blank [first, (⟨4,3,1,4⟩ : Range).loan 0 1] = none := rfl
example : snapshot sample blank [first, probe 4 false] = none := rfl
example : (snapshot sample blank [first, probe 2 true]).isSome = true := rfl
example : snapshot sample blank [{probe 1 true with formal := 0}, probe 5 false] = none := rfl
example : (snapshot sample blank [{probe 1 false with formal := 0}, probe 5 false]).isSome =
    true := rfl
example : snapshot sample blank [first, ⟨1, ⟨0, []⟩, false, false⟩] = none := rfl
example : snapshot sample blank [first, ⟨1, ⟨2, []⟩, true, false⟩] = none := rfl
example : snapshot sample blank [first, {last with formal := 0}] = none := rfl
example : snapshot sample blank [⟨0, ⟨6, [.deref]⟩, true, false⟩] = none := rfl
example : snapshot (setSlot sample 0 (some (.array [.unit, .vacant]))) blank [first] = none := rfl
example : restore (setSlot blank 0 (some (.array [x]))) [first] sample = none := rfl
example : restore blank [first] sample = none := rfl
example : (write sample ⟨0, ⟨7, []⟩, true, true⟩ (.array [x, y])).bind (fun t => t 7) =
    some (.vector [x, y] 8) := rfl
example : (restore (setSlot (setSlot blank 0 (some (.array [x,x]))) 1 (some (.array [y,y])))
    [first, last] sample).bind (fun t => t 0) = some (.array [x,x,y,y]) := rfl

end Makoto.S1.Loans
