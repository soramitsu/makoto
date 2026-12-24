import LoanControlTotal

/-! A separate small-step machine. Blocks push pending statements and
loops push a restart frame. Unwinding a labelled jump consumes exactly
one depth unit per intervening loop. -/
namespace Makoto.S1.Control
set_option autoImplicit false

inductive Cont (Op : Type) where
  | block (next : Tree Op)
  | restart (head : Op) (slot : Nat) (body : Tree Op)

inductive Config (S Op V : Type) where
  | enter (tree : Tree Op) (stack : List (Cont Op)) (s : S) (i : Nat)
  | unwind (exit : Done S V) (stack : List (Cont Op))

variable {S Op C V : Type}

def pop (r : Done S V) (top : Cont Op) (k : List (Cont Op)) : Config S Op V :=
  match top with
  | .block b => match r.label with
    | .normal => .enter b k r.state r.cursor
    | _ => .unwind r k
  | .restart h j a => match r.label with
    | .jump true 0 => .unwind (proceed r.state r.cursor) k
    | .jump b (d+1) => .unwind ⟨.jump b d,r.state,r.cursor⟩ k
    | .ret _ => .unwind r k
    | .normal | .jump false 0 => .enter (.loop h j a) k r.state r.cursor

def tick (m : Model S Op C V) (o : Nat → C) : Config S Op V → Option (Config S Op V)
  | .unwind _ [] => none
  | .unwind r (top::k) => some (pop r top k)
  | .enter c k s i => match c with
    | .skip => some (.unwind (proceed s i) k)
    | .run ops => (m.run (o i) ops s).map fun t => .unwind (proceed t (i+1)) k
    | .seq a b => some (.enter a (.block b::k) s i)
    | .branch j a b => (m.test j s).map fun cond => .enter (if cond then a else b) k s i
    | .jump b d => some (.unwind ⟨.jump b d,s,i⟩ k)
    | .stop none => some (.unwind ⟨.ret none,s,i⟩ k)
    | .stop (some j) => (m.result j s).map fun v => .unwind ⟨.ret (some v),s,i⟩ k
    | .loop h j a => do
      let t ← m.run (o i) h s
      let cond ← m.test j t
      if cond then return .enter a (.restart h j a::k) t (i+1)
      else return .unwind (proceed t (i+1)) k

inductive Path (step : S → Option S) : S → S → Prop
  | done (s : S) : Path step s s
  | next {s t u} : step s = some t → Path step t u → Path step s u

variable {step : S → Option S} {s t u : S}

theorem Path.one (h : step s = some t) : Path step s t := .next h (.done _)

theorem Path.thenDo (a : Path step s t) (b : Path step t u) : Path step s u := by
  induction a with
  | done => exact b
  | next h _ ih => exact .next h (ih b)

/-- Every possible prefix of a successful execution has the same suffix
destination. Failure and terminality both have no successor. -/
theorem Path.resume (finish : Path step s t) (terminal : step t = none)
    (ran : Path step s u) : Path step u t := by
  induction ran with
  | done => exact finish
  | next first _ ih =>
    cases finish with
    | done => simp [terminal] at first
    | next next _ =>
      rw [next] at first
      cases first
      exact ih (by assumption)

theorem Path.progress (finish : Path step s t) (terminal : step t = none)
    (ran : Path step s u) : u = t ∨ ∃ v, step u = some v ∧ Path step v t := by
  cases finish.resume terminal ran with
  | done => exact .inl rfl
  | next h path => exact .inr ⟨_,h,path⟩

#print axioms Path.progress
end Makoto.S1.Control
