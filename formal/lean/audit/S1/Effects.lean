import Soundness

/- Core §§3, 4.3 and 6. The observer projects the storage owned by an
   enclosing caller. A function's private locals and its return slot stay
   outside that projection. The visible addresses can be individual fields
   or elements, so narrowing a loan may restrict it to a subrange. -/
namespace Makoto.S1

inductive Effect where
  | io | alloc | fs | net | time | rand | env | thread
  deriving DecidableEq

def Effect.rank : Effect → Nat
  | .io => 0
  | .alloc => 1
  | .fs => 2
  | .net => 3
  | .time => 4
  | .rand => 5
  | .env => 6
  | .thread => 7

namespace Effects

structure World where
  input : Nat → Option UInt8
  cursor : Nat
  stdout : List UInt8
  stderr : List UInt8
  history : List Effect

def World.finite (xs : List (Option UInt8)) : World :=
  ⟨fun i => xs[i]?.getD none, 0, [], [], []⟩

theorem exhausted (xs : List (Option UInt8)) {i : Nat} (done : xs.length ≤ i) :
    (World.finite xs).input i = none := by
  simp [World.finite, List.getElem?_eq_none done]

-- Non-console operations record their effect. Their private data and
-- host responses belong to the primitive semantics.
inductive Event where
  | read
  | write (bytes : List UInt8)
  | writeErr (bytes : List UInt8)
  | charge (kind : Effect)

def Event.kind : Event → Effect
  | .charge k => k
  | _ => .io

def World.step (w : World) (event : Event) : World :=
  let u := {w with history := w.history ++ [event.kind]}
  match event with
  | .read => {u with cursor := w.cursor + 1}
  | .write bs => {u with stdout := w.stdout ++ bs}
  | .writeErr bs => {u with stderr := w.stderr ++ bs}
  | .charge _ => u

def World.readByte (w : World) := (w.input w.cursor, w.step .read)

inductive Trace (allow : Effect → Prop) : World → World → Prop where
  | refl (w) : Trace allow w w
  | step (w) (e : Event) (ok : allow e.kind) : Trace allow w (w.step e)
  | trans {s t u} (first : Trace allow s t) (rest : Trace allow t u) : Trace allow s u

variable {a b : Effect → Prop} {w u z : World}

theorem Trace.weaken (r : Trace a w u) (sub : ∀ e, a e → b e) : Trace b w u := by
  induction r with
  | refl => exact .refl _
  | step _ e ok => exact .step _ e (sub _ ok)
  | trans _ _ left right => exact .trans left right

structure Audit (allow : Effect → Prop) (s t : World) : Prop where
  stream : t.input = s.input
  consumed : s.cursor ≤ t.cursor
  output : s.stdout <+: t.stdout
  errors : s.stderr <+: t.stderr
  charged : ∃ added, t.history = s.history ++ added ∧ ∀ e ∈ added, allow e
  quiet : ¬ allow .io → t.cursor = s.cursor ∧ t.stdout = s.stdout ∧ t.stderr = s.stderr

theorem Trace.audit (r : Trace a w u) : Audit a w u := by
  induction r with
  | refl => exact ⟨rfl, Nat.le_refl _, by simp, by simp, ⟨[],by simp⟩, by simp⟩
  | step s e ok =>
    refine ⟨?_,?_,?_,?_,⟨[e.kind],?_,by simpa⟩,?_⟩ <;>
      cases e <;> simp_all [World.step,Event.kind]
  | trans _ _ first rest =>
    refine ⟨rest.stream.trans first.stream, Nat.le_trans first.consumed rest.consumed,
      first.output.trans rest.output, first.errors.trans rest.errors, ?_, ?_⟩
    · obtain ⟨xs,start,granted⟩ := first.charged
      obtain ⟨ys,finish,more⟩ := rest.charged
      exact ⟨xs ++ ys, by rw [finish,start,List.append_assoc], fun e h =>
        (List.mem_append.mp h).elim (granted e) (more e)⟩
    · intro no
      obtain ⟨p,q,r⟩ := first.quiet no
      obtain ⟨h,i,j⟩ := rest.quiet no
      exact ⟨h.trans p, i.trans q, j.trans r⟩

structure Policy where
  effects : Nat → List Effect
  grant : Nat → Effect → Prop

def Policy.allows (d : Policy) (id : Nat) (e : Effect) := e ∈ d.effects id

structure View (S K A : Type) where
  world : S → World
  read : S → K → A
  writable : S → K → Prop

variable {S V K A : Type} {o : View S K A} {d : Policy}
  {p : Program S V} {s t r : S}

structure Frame (o : View S K A) (s t : S) : Prop where
  narrower : ∀ k, o.writable t k → o.writable s k
  preserved : ∀ k, ¬ o.writable s k → o.read t k = o.read s k

theorem Frame.trans (left : Frame o s t) (right : Frame o t r) : Frame o s r :=
  ⟨fun k h => left.narrower k (right.narrower k h), fun k outside =>
    (right.preserved k fun h => outside (left.narrower k h)).trans (left.preserved k outside)⟩

structure Respects (o : View S K A) (allow : Effect → Prop) (s t : S) : Prop where
  frame : Frame o s t
  trace : Trace allow (o.world s) (o.world t)

theorem Respects.refl (s : S) : Respects o a s s :=
  ⟨⟨fun _ h => h, fun _ _ => rfl⟩,.refl _⟩

theorem Respects.trans (left : Respects o a s t) (right : Respects o a t r) :
    Respects o a s r :=
  ⟨left.frame.trans right.frame, left.trace.trans right.trace⟩

/-- Argument evaluation precedes the call. Entering a child may narrow
access but preserves visible storage. Resuming installs the child's
world and writes, and cannot enlarge the original caller's authority. -/
structure Boundary (o : View S K A) (enter : S → S) (resume : S → S → V → S) : Prop where
  loan : ∀ s k, o.writable (enter s) k → o.writable s k
  bind : ∀ s, o.read (enter s) = o.read s ∧ o.world (enter s) = o.world s
  restore : ∀ s t v k, o.writable (resume s t v) k → o.writable s k
  commit : ∀ s t v, o.read (resume s t v) = o.read t ∧ o.world (resume s t v) = o.world t

def check (o : View S K A) (d : Policy) (i : Nat) : Code S V → Prop
  | .act op => ∀ s t, op.run s (.ok t) → Respects o (d.allows i) s t
  | .seq c rest | .branch _ c rest => check o d i c ∧ check o d i rest
  | .loop _ _ c => check o d i c
  | .call j enter resume =>
    (∀ e, d.allows j e → d.allows i e) ∧ Boundary o enter resume
  | _ => True

structure Checked (o : View S K A) (d : Policy) (p : Program S V) : Prop where
  ordered : ∀ i, (d.effects i).Pairwise (fun x y => x.rank < y.rank)
  granted : ∀ i e, d.allows i e → d.grant i e
  body : ∀ i, check o d i (p.lookup i).body

section
variable {enter : S → S} {resume : S → S → V → S}

theorem Boundary.propagate (edge : Boundary o enter resume) (sub : ∀ e, a e → b e)
    (child : Respects o a (enter s) t) : Respects o b s t := by
  have prepared : Respects o b s (enter s) :=
    ⟨⟨edge.loan s, fun k _ => congrFun (edge.bind s).1 k⟩, by rw [(edge.bind s).2]; exact .refl _⟩
  exact prepared.trans ⟨child.frame, child.trace.weaken sub⟩

theorem Boundary.returned (edge : Boundary o enter resume) (sub : ∀ e, a e → b e)
    (child : Respects o a (enter s) t) (v : V) : Respects o b s (resume s t v) := by
  have entered := edge.propagate sub child
  obtain ⟨storage,world⟩ := edge.commit s t v
  exact ⟨⟨edge.restore s t v, fun k h =>
    (congrFun storage k).trans (entered.frame.preserved k h)⟩, world.symm ▸ entered.trace⟩

end

/-- No precondition or termination hypothesis is needed for confinement.
For a prefix ending inside a child, use the narrower child frame directly
without fabricating a return. -/
theorem run (ok : Checked o d p) {c : Code S V} {x : Flow V} {g : Prop}
    (ran : Run p c s t x g) : ∀ i, check o d i c → Respects o (d.allows i) s t := by
  induction ran with
  | cut | skip | error | check | abort | ret | brk | cont => exact fun _ _ => .refl _
  | act transition => exact fun _ h => h _ _ transition
  | seq _ _ left right => exact fun i h => (left i h.1).trans (right i h.2)
  | stop _ _ left | yes _ _ left => exact fun i h => left i h.1
  | no _ _ right => exact fun i h => right i h.2
  | repeatRound _ _ _ round rest => exact fun i h => (round i h).trans (rest i h)
  | leave _ _ round => exact fun i h => round i h
  | call _ child => exact fun _ h => h.2.returned h.1 (child _ (ok.body _)) _
  | propagate _ _ child => exact fun _ h => h.2.propagate h.1 (child _ (ok.body _))

variable {i : Nat} {x : Flow V} {g : Prop}

theorem confined (ok : Checked o d p) (ran : Run p (p.lookup i).body s t x g) :
    Frame o s t ∧ Audit (d.allows i) (o.world s) (o.world t) ∧
    Trace (d.grant i) (o.world s) (o.world t) := by
  have h := run ok ran i (ok.body i)
  exact ⟨h.frame,h.trace.audit,h.trace.weaken (ok.granted i)⟩

theorem correct (ok : Checked o d p) (functional : Correct p)
    (pre : (p.lookup i).pre s) (ran : Run p (p.lookup i).body s t x g) :
    Respects o (d.allows i) s t ∧ g ∧
    (x = .cut ∨ ∃ v, x = .ret v ∧ (p.lookup i).post s t v) :=
  ⟨run ok ran i (ok.body i), functional.safe i s pre _ _ _ ran⟩

theorem completes (ok : Checked o d p) (functional : Correct p)
    (pre : (p.lookup i).pre s) (total : (p.lookup i).total = true) :
    Terminates p (p.lookup i).body s ∧
    ∃ t v g, Run p (p.lookup i).body s t (.ret v) g ∧ g ∧ (p.lookup i).post s t v ∧
      Respects o (d.allows i) s t := by
  obtain ⟨term,u,v,h,ran,checked,post⟩ := functional.total i s pre total
  exact ⟨term,u,v,h,ran,checked,post,run ok ran i (ok.body i)⟩

namespace Console

-- A call loans one address, consumes a response and echoes a supplied
-- byte. The response slot is private. The caller gets the return value.
structure State where
  cells : Nat → UInt8
  loan : Nat → Bool
  last : Option UInt8
  world : World

def view : View State Nat UInt8 := ⟨State.world,State.cells,fun s k => s.loan k = true⟩

def enter (s : State) : State :=
  {s with loan := fun k => s.loan k && (k == 1), last := none}

def resume (s t : State) (v : Option UInt8) : State :=
  {s with last := v, cells := t.cells, world := t.world}

theorem boundary : Boundary view enter resume := by
  constructor <;> simp [view,enter,resume]
  exact fun _ _ h _ => h

def consumed (s : State) : State :=
  {s with last := s.world.readByte.1, world := s.world.readByte.2}

def read := Op.checked (fun s => .ok (consumed s))

def copyByte := Op.checked fun s : State =>
  if s.loan 1 then
    .ok {s with cells := fun k => if k = 1 then s.last.getD 0 else s.cells k}
  else .error ⟨1,0,"loan",1⟩

def echo := Op.checked fun s : State =>
  .ok {s with world := s.world.step (.write s.last.toList)}

abbrev Body := Code State (Option UInt8)
def child : Body := .seq (.act read) (.seq (.act copyByte) (.seq (.act echo) (.ret State.last)))
def parent : Body := .seq (.call 1 enter resume) (.ret State.last)
def policy : Policy := ⟨fun _ => [.io],fun _ e => e = .io⟩

private theorem read_ok : check view policy 1 (.act read : Body) := by
  intro s t step
  change Except.ok (consumed s) = Except.ok t at step
  cases step
  exact ⟨⟨fun _ h => h,fun _ _ => rfl⟩,.step s.world .read (by simp [policy,Policy.allows,Event.kind])⟩

private theorem echo_ok : check view policy 1 (.act echo : Body) := by
  intro s t step
  simp [echo,Op.checked] at step
  subst t
  exact ⟨⟨fun _ h => h,fun _ _ => rfl⟩,
    .step s.world (.write s.last.toList) (by simp [policy,Policy.allows,Event.kind])⟩

private theorem copy_ok : check view policy 1 (.act copyByte : Body) := by
  intro s t step
  by_cases h : s.loan 1 = true
  · simp [copyByte,Op.checked,h] at step
    subst t
    refine ⟨⟨fun _ can => can,?_⟩,.refl _⟩
    intro k outside
    have diff : k ≠ 1 := by rintro rfl; exact outside h
    simp [view,diff]
  · simp [copyByte,Op.checked,h] at step

def program : Program State (Option UInt8) :=
  ⟨fun i => ⟨if i = 0 then parent else child, fun s => s.loan 1,
    fun s t v => v = s.world.input s.world.cursor ∧ t.cells 1 = v.getD 0, true⟩,
    measureOrder (fun e => if e.1 = 0 then 1 else 0)⟩

theorem checked : Checked view policy program := by
  constructor
  · simp [policy]
  · simp [Policy.allows,policy]
  · intro i
    by_cases h : i = 0
    · simp only [program,h,if_true]
      exact ⟨⟨fun _ ok => ok,boundary⟩,trivial⟩
    · simp only [program,h,if_false]
      exact ⟨read_ok,copy_ok,echo_ok,trivial⟩

theorem functional : Correct program := by
  apply sound
  intro i s pre
  change s.loan 1 = true at pre
  by_cases h : i = 0
  · simp [program,h,parent,wp,thenPost,returns,enter,resume,measureOrder,pre]
    exact Nat.zero_lt_succ 0
  · simp [program,h,child,wp,thenPost,returns,read,copyByte,echo,Op.checked,consumed,
      World.readByte,pre]

-- The call is suspended after the read, before any write or return.
theorem suspended (s : State) :
    Run program (program.lookup 0).body s (consumed (enter s)) .cut (True ∧ True) := by
  apply Run.stop (x := .cut) _ (by simp)
  exact .propagate (x := .cut) (.seq (.act rfl) .cut) (by simp)

theorem hidden_read : ¬ check view ⟨fun _ => [],fun _ _ => True⟩ 1 (.act read : Body) := by
  intro ok
  let s : State := ⟨fun _ => 0,fun _ => false,none,.finite []⟩
  have quiet := (ok s (consumed s) rfl).trace.audit.quiet (by simp [Policy.allows])
  exact Nat.succ_ne_zero 0 quiet.1

theorem missing_call :
    ¬ check view ⟨fun j => if j = 1 then [.io] else [],fun _ _ => True⟩ 0 parent := by
  intro ok
  have bad := ok.1.1 .io (by simp [Policy.allows])
  simp [Policy.allows] at bad

theorem missing_grant : ¬ Checked view {policy with grant := fun _ _ => False} program := by
  intro ok
  exact ok.granted 1 .io (by simp [Policy.allows,policy])

theorem widened_loan :
    ¬ Boundary view (fun s => {enter s with loan := fun _ => true}) resume := by
  intro ok
  let s : State := ⟨fun _ => 0,fun _ => false,none,.finite []⟩
  have bad : false = true := ok.loan s 0 rfl
  contradiction

theorem forged_resume :
    ¬ Boundary view enter (fun s t v => {resume s t v with cells := fun _ => 1}) := by
  intro ok
  let s : State := ⟨fun _ => 0,fun _ => false,none,.finite []⟩
  have bad : (1 : UInt8) = 0 := congrFun (ok.commit s s none).1 0
  exact (by decide : (1 : UInt8) ≠ 0) bad

end Console

end Effects
end Makoto.S1
