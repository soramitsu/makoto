import ValidatorBridgeDFS

/-! Small steps of the explicit stack used by the E0910 cycle check.
    Each list is stored top-first. A parent records its active vertex and
    the edge list to resume on return. The outer frame scans roots. Colors
    are stored separately, updated when descending or finishing a vertex.
    Stop on the first diagnostic since success requires no diagnostics. -/
namespace Makoto.S1.ValidatorBridge.Stack
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive Color where
  | white | gray | black
  deriving DecidableEq

inductive Context where
  | roots
  | parent (vertex : Nat) (later : List Nat) (below : Context)

def Context.path : Context → List Nat
  | .roots => []
  | .parent i _ c => i::c.path

def Context.other : Context → Nat → Bool
  | .roots,_ => true
  | .parent i _ _,j => j != i

def Context.inner : Context → Bool
  | .roots => false
  | .parent .. => true

inductive State where
  | active (context : Context) (pending : List Nat) (colors : Nat → Color)
  | success
  | diagnostic

def put (colors : Nat → Color) (i : Nat) (color : Color) (j : Nat) : Color :=
  if j = i then color else colors j

def start (g : Graph) : State := .active .roots (List.range g.length) (fun _ => .white)

def step (g : Graph) : State → State
  | .active .roots [] _ => .success
  | .active (.parent i later below) [] colors => .active below later (put colors i .black)
  | .active c (i::rest) colors =>
    if !c.other i || i ≥ g.length then .active c rest colors
    else match colors i with
      | .white => .active (.parent i rest c) (g.getD i []) (put colors i .gray)
      | .gray => if c.inner then .diagnostic else .active c rest colors
      | .black => .active c rest colors
  | .success => .success
  | .diagnostic => .diagnostic

inductive Run (g : Graph) : State → State → Prop
  | refl (s : State) : Run g s s
  | next {s t : State} : Run g (step g s) t → Run g s t

variable {g : Graph} {a b d : State} {c : Context} {s : Paint} {xs : List Nat} {i : Nat}

theorem Run.thenRun (first : Run g a b) (next : Run g b d) : Run g a d := by
  induction first with
  | refl => exact next
  | next _ ih => exact .next (ih next)

private theorem Run.stationary (r : Run g a b) (fixed : step g a = a) : a = b := by
  induction r with
  | refl => rfl
  | next _ ih => exact fixed.symm.trans (ih (congrArg _ fixed))

theorem Run.deterministic (left : Run g a b) (right : Run g a d)
    (fb : step g b = b) (fd : step g d = d) : b = d := by
  induction left generalizing d with
  | refl => exact right.stationary fb
  | next prev ih =>
    cases right with
    | refl => exact (Run.next prev).stationary fd |>.symm
    | next other => exact ih other fb fd

private def colors (c : Context) (s : Paint) (j : Nat) : Color :=
  if s.stamp j ≠ 0 then .black else if j ∈ c.path then .gray else .white

private def state (c : Context) (s : Paint) (xs : List Nat) : State := .active c xs (colors c s)

private def visible (c : Context) (xs : List Nat) : List Nat := xs.filter c.other

private theorem push (fresh : ¬ s.stamp i ≠ 0) (later : List Nat) :
    put (colors c s) i .gray = colors (.parent i later c) s := by
  funext j
  by_cases eq : j = i <;> simp [put,colors,eq,Context.path,fresh]

private theorem pop (later : List Nat) :
    put (colors (.parent i later c) s) i .black = colors c (s.finish i) := by
  funext j
  by_cases eq : j = i <;> simp [put,colors,eq,Context.path,Paint.finish]

private theorem empty (g : Graph) (s : Paint) (vis : visible c xs = []) :
    Run g (state c s xs) (state c s []) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    cases hit : c.other x with
    | true => simp [visible,hit] at vis
    | false =>
      apply Run.next
      simp only [state,step,hit,Bool.not_false,Bool.true_or,ite_true]
      exact ih (by simpa [visible,hit] using vis)

private theorem front {tail : List Nat} (g : Graph) (s : Paint) (vis : visible c xs = i::tail) :
    ∃ ys, c.other i = true ∧ visible c ys = tail ∧ Run g (state c s xs) (state c s (i::ys)) := by
  induction xs with
  | nil => simp [visible] at vis
  | cons x xs ih =>
    cases hit : c.other x with
    | true =>
      simp [visible,hit] at vis
      obtain ⟨rfl,rfl⟩ := vis
      exact ⟨xs,hit,rfl,.refl _⟩
    | false =>
      obtain ⟨ys,ok,rest,ran⟩ := ih (by simpa [visible,hit] using vis)
      refine ⟨ys,ok,rest,.next ?_⟩
      simp only [state,step,hit,Bool.not_false,Bool.true_or,ite_true]
      exact ran

private def ending (c : Context) : Option Paint → State
  | none => .diagnostic
  | some s => state c s []

private theorem simulates {path pending : List Nat} (matchesPath : c.path = path)
    (matchesEdges : visible c xs = pending) :
    Run g (state c s xs) (ending c (sweep g path s pending)) := by
  induction path,s,pending using sweep.induct g generalizing c xs with
  | case1 path s =>
    rw [sweep]
    exact empty g s matchesEdges
  | case2 path s i rest beyond tail =>
    rw [sweep,if_pos beyond]
    obtain ⟨ys,_,more,skip⟩ := front g s matchesEdges
    refine skip.thenRun (.next ?_)
    simp only [state,step,decide_eq_true beyond,Bool.or_true,ite_true]
    exact tail matchesPath more
  | case3 path s i rest lt seen tail =>
    rw [sweep,if_neg lt,if_pos seen]
    obtain ⟨ys,hit,more,skip⟩ := front g s matchesEdges
    refine skip.thenRun (.next ?_)
    have black : colors c s i = .black := by simp [colors,seen]
    simp [state,step,hit,lt,black]
    exact tail matchesPath more
  | case4 path s i rest lt fresh cycle =>
    rw [sweep,if_neg lt,if_neg fresh,if_pos cycle]
    obtain ⟨ys,hit,_,skip⟩ := front g s matchesEdges
    refine skip.thenRun (.next ?_)
    have gray : colors c s i = .gray := by simp [colors,fresh,matchesPath,cycle]
    have parent : c.inner = true := by
      cases c with
      | roots => simp [Context.path,← matchesPath] at cycle
      | parent => rfl
    simp [state,step,hit,lt,gray,parent,ending]
    exact .refl _
  | case5 path s i rest lt fresh unseen deep tail =>
    rw [sweep,if_neg lt,if_neg fresh,if_neg unseen]
    obtain ⟨ys,hit,more,skip⟩ := front g s matchesEdges
    refine skip.thenRun (.next ?_)
    have white : colors c s i = .white := by simp [colors,fresh,matchesPath,unseen]
    simp only [state,step,hit,Bool.not_true,Bool.false_or,decide_eq_false lt,Bool.false_eq_true,
      ↓reduceIte,white,push fresh ys]
    have descent := deep (c := .parent i ys c) (xs := g.getD i [])
      (by simp [Context.path,matchesPath]) rfl
    cases branch : sweep g (i::path) s (outgoing g i) with
    | none =>
      rw [branch] at descent
      exact descent
    | some t =>
      rw [branch] at descent
      refine descent.thenRun (.next ?_)
      simp only [ending,state,step,pop,Option.bind_eq_bind,Option.bind_some]
      exact tail t matchesPath more

theorem terminates (g : Graph) :
    Run g (start g) (if (traverse g).isSome then .success else .diagnostic) := by
  have trace := simulates (g := g) (c := .roots) (s := initial) (path := [])
    (pending := List.range g.length) (xs := List.range g.length) rfl
    (by simp [visible,Context.other])
  have beginState : state .roots initial (List.range g.length) = start g := by
    rfl
  rw [beginState,← show traverse g = sweep g [] initial (List.range g.length) from rfl] at trace
  cases done : traverse g with
  | none => rw [done] at trace; exact trace
  | some t =>
    rw [done] at trace
    exact trace.thenRun (.next (.refl _))

theorem diagnostic_iff : Run g (start g) .diagnostic ↔ Cycle g := by
  rw [← cycle_iff]
  have trace := terminates g
  cases done : traverse g with
  | none => rw [done] at trace; exact ⟨fun _ => rfl,fun _ => trace⟩
  | some t =>
    rw [done] at trace
    constructor
    · intro failed
      have : State.diagnostic = .success := failed.deterministic trace rfl rfl
      contradiction
    · intro bad; contradiction

theorem success_iff : Run g (start g) .success ↔ (traverse g).isSome = true := by
  have trace := terminates g
  cases done : traverse g with
  | some t => rw [done] at trace; exact ⟨fun _ => rfl,fun _ => trace⟩
  | none =>
    rw [done] at trace
    constructor
    · intro ok
      have : State.success = .diagnostic := ok.deterministic trace rfl rfl
      contradiction
    · intro bad; contradiction

/-- Execute exactly the supplied number of transitions. Both endpoints
    absorb further transitions, and an unfinished stack cannot be accepted. -/
def steps (g : Graph) : Nat → State → State
  | 0,x => x
  | n+1,x => steps g n (step g x)

theorem run_iff : Run g a b ↔ ∃ n, steps g n a = b := by
  constructor
  · intro trace
    induction trace with
    | refl => exact ⟨0,rfl⟩
    | next _ ih =>
      obtain ⟨n,done⟩ := ih
      exact ⟨n+1,done⟩
  · rintro ⟨n,done⟩
    induction n generalizing a with
    | zero => exact done ▸ Run.refl _
    | succ _ ih => exact .next (ih done)

/-- Visit both roots. This graph has a self edge, a repeated edge
    to a finished node and an out-of-range target. -/
theorem finished : let h : Graph := [[2,1,1,0],[]]
    steps h 8 (start h) ≠ .success ∧ steps h 9 (start h) = .success := by
  refine ⟨?_,rfl⟩
  intro bad
  cases bad

/-- The first root is isolated. The gray target reached from #2 is #1. -/
theorem backEdge : let h : Graph := [[],[2],[1]]
    steps h 4 (start h) ≠ .diagnostic ∧ steps h 5 (start h) = .diagnostic := by
  refine ⟨?_,rfl⟩
  intro bad
  cases bad

#print axioms run_iff
#print axioms finished
#print axioms backEdge
#print axioms terminates
#print axioms diagnostic_iff
#print axioms success_iff
end Makoto.S1.ValidatorBridge.Stack
