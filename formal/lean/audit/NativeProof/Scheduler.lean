import audit.NativeProof.SchedulerControls
import audit.NativeProof.InitialCase

namespace NativeProof.Scheduler
open SchedulerSource ScalarConstruction ScalarNodes Worklist Prefix

abbrev Graph := List (Node Row)
abbrev Semantic := List (CaseState Nat) × Branches

structure Cursor where
  changed : List Nat := []
  gates : List Nat := []
  splits : List Nat := []
  ending : Option Reason := none

/-- A checked expansion has the split positions of its certificate, or none.
`produce` is the selection that the search of revision 48cecfbf made on the
way. In np_expand.mkt a search ends at the position it finds and gives the
checker no branches, so that mode is a record. -/
inductive Cuts where | disabled | replay (remaining : List Nat) | produce
structure Control where
  cursors : List Cursor := []
  steps : Nat := 0
  splitIndex : Nat := 0
  probes : Nat := 0
  cuts : Cuts := .disabled
  selected : List Nat := []

structure State where
  ctrl : Control
  view : Semantic

inductive Error where
  | stackLimit | stepLimit | rowLimit | branchLimit | overflow | invalid
  deriving DecidableEq

/-- Search and numeric conflict tests decide only whether to stop on a prefix.
Their results can vary arbitrarily without changing the coverage theorem. -/
structure Hints where
  opposite : Marks → Bool
  difference : Nat → Marks → Bool
  refute : Marks → Bool

def representable (width : Nat) (marks : Marks) : Bool :=
  marks.all fun (r,p) => p || (List.range width).all fun i => r (i+1) != -(2^127 : Int)

inductive Event (graph : Graph) where
  | admin
  | record (id : Nat) (r : Row) (atNode : graph[id]? = some (.atom r))
  | visit (id : Nat) (n : Node Row) (atNode : graph[id]? = some n)
  | fork (id : Nat) (first : Bool)
  | emit (why : Reason)

def Event.action : Event graph → Action Nat
  | .admin => .next | .record i r _ => .record i r
  | .visit i n _ => .gate (gateOf i n) | .fork i b => .fork i b | .emit why => .stop why

theorem Event.allowed (e : Event graph) (m : Nat → Bool) (xs : List Int)
    (h : valid (fun r => decide (0 ≤ value r xs)) m graph) : AllowedAction m xs e.action := by
  cases e with
  | admin | fork | emit => trivial
  | record i r atNode => exact h _ _ atNode
  | visit i n atNode =>
    have rootOf : (gateOf i n).ids.root = i := by cases n <;> rfl
    apply (plan_agrees xs graph m h (.gate (gateOf i n) (.halt .finished)) ?_).1
    exact ⟨⟨n,by rwa [rootOf],by rw [rootOf]⟩,trivial⟩

/-- Concrete actions update the current case, its alternative and the
accumulated output. A failed local Boolean transfer discards the current
case and leaves all its siblings intact. -/
def commit (e : Event graph) (v : Semantic) : Option Semantic := do
  let c :: rest := v.1 | none
  match e with
  | .admin => return v
  | .record id r _ =>
    let p ← c.known id
    return (⟨c.known,c.marks ++ [(r,polarity p)]⟩::rest,v.2)
  | .visit i n _ =>
    let next := Worklist.step c.known (gateOf i n)
    if continues next.isSome then
      let s ← next
      return (⟨s,c.marks⟩::rest,v.2)
    else return (rest,v.2)
  | .fork id first =>
    let (p,q) := forkValues (c.known id) first
    return (alternatives ⟨write c.known id p,c.marks⟩ ⟨write c.known id q,c.marks⟩ rest,v.2)
  | .emit _ => return (rest,appendTerminal v.2 (materialize actual c.marks))

theorem commit_tick (e : Event graph) (v : Semantic) :
    commit e v = tick e.action v.1 v.2 := by
  rcases v with ⟨stack,bs⟩
  cases stack with
  | nil => simp [commit,tick]
  | cons c tail =>
    cases e with
    | admin => rfl
    | record i r found => cases h : c.known i <;> simp [commit,tick,Event.action,h,recorded_sign]
    | visit i n found => cases h : Worklist.step c.known (gateOf i n) <;>
        simp [commit,tick,Event.action,h,conflict_drops]
    | fork i b => rfl
    | emit why => simp [commit,tick,Event.action,prefix_kept,terminal_prefix]

inductive Command (g : Graph) where | go (event : Event g) (next : Control) | reject (err : Error)

/-- The two tested candidates share all previous rows, queued operations,
and known values. Each gets precisely one new changed input on its LIFO. -/
def splitCmd (g : Graph) (hints : Hints) (width : Nat) (x : Control) (c : Cursor)
    (tail : List Cursor) (case_ : CaseState Nat) (i : Nat) (first : Bool) : Command g := Id.run do
  let index := x.splitIndex + 1
  let mut next := { x with splitIndex := index }
  let mut selected := false
  match x.cuts with
  | .disabled => pure ()
  | .replay (k::ks) =>
    if k = index then
      next := {next with cuts := .replay ks}
      selected := true
  | .replay [] => pure ()
  | .produce =>
    if x.probes < 96 && case_.marks.length ≥ 3 then
      next := {next with probes := next.probes+1}
      if !representable width case_.marks then return .reject .overflow
      if hints.refute case_.marks then
        next := {next with selected := next.selected ++ [index]}
        selected := true
  if selected then return .go .admin {next with cursors := {c with ending := some .selected}::tail}
  if hints.difference index case_.marks then
    return .go .admin {next with cursors := {c with ending := some .difference}::tail}
  if tail.length ≥ maxBranches then return .reject .stackLimit
  let child := {c with changed := i::c.changed}
  return .go (.fork i first) {next with cursors := alternatives child child tail}

def choose (g : Graph) (h : Hints) (width : Nat) (x : Control) (c : Cursor)
    (rest : List Cursor) (current : CaseState Nat) (emitted : Nat) : Command g := Id.run do
  let set (top : Cursor) := {x with cursors := top::rest}
  if let some why := c.ending then
    if emitted ≥ maxBranches then return .reject .branchLimit
    if !representable width current.marks then return .reject .overflow
    return .go (.emit why) {x with cursors := rest}
  if let i :: gates := c.gates then
    let after := x.steps+1
    if stepLimit after then return .reject .stepLimit
    match found : g[i]? with
    | none => return .reject .invalid
    | some n =>
      let gate := gateOf i n
      let out := Worklist.step current.known gate
      if !continues out.isSome then return .go (.visit i n found) {x with steps := after,cursors := rest}
      let (changes,queue) := queueEffects current.known gate
      let next := {c with gates,changed := changes ++ c.changed,
                          splits := c.splits ++ (if queue then [i] else [])}
      return .go (.visit i n found) {(set next) with steps := after}
  if let i :: changes := c.changed then
    let next := {c with changed := changes, gates := visits i (InitialCase.parents g i)}
    match found : g[i]? with
    | none => return .reject .invalid
    | some (.atom r) =>
      let some p := current.known i | return .reject .invalid
      if current.marks.length ≥ maxRows then return .reject .rowLimit
      let marks := current.marks ++ [(r,polarity p)]
      let next := if h.opposite marks then {next with ending := some .opposite} else next
      return .go (.record i r found) (set next)
    | _ => return .go .admin (set next)
  if let i :: queue := c.splits then
    let c := {c with splits := queue}
    match g[i]? with
    | some (.binary op a b) =>
      if (current.known a).isSome || (current.known b).isSome then return .go .admin (set c)
      let first := match op with | .conj => false | .disj | .equiv => true
      return splitCmd g h width x c rest current a first
    | _ => return .reject .invalid
  return .go .admin (set {c with ending := some .finished})

inductive Answer where
  | complete (out : Branches)
  | rejected (why : Error)
  | unfinished

/-- The extra recursion fuel only bounds this mathematical observation.
Exhausting it produces no accepted or rejected production outcome. -/
def run (g : Graph) (h : Hints) (width : Nat) : Nat → State → Answer
  | 0, _ => .unfinished
  | fuel+1, ⟨x,(stack,bs)⟩ =>
    match x.cursors,stack with
    | [],[] => .complete bs
    | c::rest, top::tail =>
      match choose g h width x c rest top bs.length with
      | .reject why => .rejected why
      | .go evt ctl => match commit evt (top::tail,bs) with
        | none => .rejected .invalid
        | some v => run g h width fuel ⟨ctl,v⟩
    | _,_ => .rejected .invalid

theorem drained (g : Graph) (h : Hints) (width : Nat) (fuel : Nat)
    (m : Nat → Bool) (xs : List Int) (valid : valid (fun r => decide (0 ≤ value r xs)) m g)
    (s : State) (out : Branches) (live : Survives m xs s.view.1 s.view.2)
    (done : run g h width fuel s = .complete out) : Covered xs out := by
  induction fuel generalizing s with
  | zero => cases done
  | succ fuel ih =>
    obtain ⟨x,st,bs⟩ := s
    cases cursors : x.cursors with
    | nil =>
      cases st with
      | nil => simp [run,cursors] at done; subst out; simpa [Survives] using live
      | cons => simp [run,cursors] at done
    | cons c rest =>
      cases st with
      | nil => simp [run,cursors] at done
      | cons top tail =>
        cases command : choose g h width x c rest top bs.length with
        | reject why => simp [run,cursors,command] at done
        | go evt ctl =>
          cases next : commit evt (top::tail,bs) with
          | none => simp [run,cursors,command,next] at done
          | some v =>
            rw [commit_tick] at next
            apply ih ⟨ctl,v⟩
            · exact tick_survives m xs evt.action _ _ _ _ live (evt.allowed m xs valid) next
            · simpa [run,cursors,command,commit_tick,next] using done

def beginRun (g : Graph) (roots : List (Nat × Bool)) (cuts : Cuts) (h : Hints)
    (width fuel : Nat) : Answer :=
  match InitialCase.initialState g roots with
  | none => .complete []
  | some s =>
    let changed := (((InitialCase.constants g ++ roots).map Prod.fst).eraseDups).reverse
    run g h width fuel ⟨{cursors := [⟨changed,[],[],none⟩],cuts},([⟨s,[]⟩],[])⟩

theorem from_roots (g : Graph) (roots : List (Nat × Bool)) (cuts : Cuts) (h : Hints)
    (width fuel : Nat) (m : Nat → Bool) (xs : List Int) (valid : valid (fun r => decide (0 ≤ value r xs)) m g)
    (facts : ∀ i b, (i,b) ∈ roots → m i = b) (out : Branches)
    (done : beginRun g roots cuts h width fuel = .complete out) : Covered xs out := by
  obtain ⟨s,started,agrees⟩ := InitialCase.survives g _ m roots valid facts
  apply drained g h width fuel m xs valid ⟨{cursors :=
    [⟨(((InitialCase.constants g ++ roots).map Prod.fst).eraseDups).reverse,[],[],none⟩],cuts},([⟨s,[]⟩],[])⟩ out
  · exact Or.inl ⟨_,List.mem_cons_self,agrees,by simp [Ready]⟩
  · simpa [beginRun,started] using done

end NativeProof.Scheduler
