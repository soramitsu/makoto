import ConcreteScalarBank

/- The two interpreters share the normalized control and expression skeleton.
   The machine state and primitive arithmetic have distinct representations. -/
namespace NiuePay.ConcreteScalar

structure Value where
  v : Int
  w : Nat := 0
  aux : Int := 0
  auxWidth : Nat := 0
  deriving Inhabited

def num (x : Int) : Value := { v := x }
def bits (a : Words) (w : Nat) (x : Int) : Value := { v := a.cast w x, w }
def Value.u (x : Value) := x.v.toNat
def Value.truth (x : Value) := x.v != 0
def pair (x y : Value) : Value := { x with aux := y.v, auxWidth := y.w }
def Value.field (x : Value) (n : Nat) : Value :=
  if n = 0 then x else { v := x.aux, w := x.auxWidth }

def assign (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

structure Cells where
  arg : Nat → Value
  reply : Nat → Value := fun _ => default
  idx : Nat → Nat := fun _ => 0
  carry : Nat → Array Value := fun _ => #[]
  trapped : Bool := false

def Cells.cell (c : Cells) (i j : Nat) : Value := (c.carry i)[j]?.getD default

structure Result where
  value : Value := default
  store : Option (Dest × Int) := none
  fail : Bool := false

abbrev Expr := Words → Cells → Value
abbrev Exprs := Words → Cells → Array Value
abbrev Event := Words → Cells → CBank → Result

inductive Cmd where
  | skip
  | action (slot : Option Nat) (fn : Event)
  | seq (head tail : Cmd)
  | branch (guard : Expr) (yes no : Cmd)
  | loop (slot : Nat) (lo hi : Expr) (init : Exprs) (body : Cmd) (next : Exprs)

structure Sem (α : Type) where
  words : Words
  read : α → CBank
  update : α → Dest → Int → α

def sail : Sem SailBank := ⟨vectors, lower, updateVec⟩
def runtime : Sem CBank := ⟨integers, id, updateInt⟩

structure State (α : Type) where
  bank : α
  cells : Cells

def compileState (s : State SailBank) : State CBank := ⟨lower s.bank, s.cells⟩

def fire (m : Sem α) (slot : Option Nat) (fn : Event) (s : State α) : State α :=
  if s.cells.trapped then s else
  let r := fn m.words s.cells (m.read s.bank)
  let bank := match r.store with
    | none => s.bank
    | some (d,v) => m.update s.bank d v
  let replies := match slot with
    | none => s.cells.reply
    | some k => assign s.cells.reply k r.value
  ⟨bank, { s.cells with reply := replies, trapped := r.fail }⟩

def bindCarry (m : Sem α) (slot : Nat) (f : Exprs) (s : State α) : State α :=
  if s.cells.trapped then s else
  ⟨s.bank, { s.cells with carry := assign s.cells.carry slot (f m.words s.cells) }⟩

def tick (slot i : Nat) (s : State α) : State α :=
  if s.cells.trapped then s else
  ⟨s.bank, { s.cells with idx := assign s.cells.idx slot i }⟩

def run (m : Sem α) : Cmd → State α → State α
  | .skip, s => s
  | .action slot fn, s => fire m slot fn s
  | .seq a b, s => run m b (run m a s)
  | .branch guard yes no, s =>
    if (guard m.words s.cells).truth then run m yes s else run m no s
  | .loop k lo hi init body next, s =>
    let start := (lo m.words s.cells).u
    let stop := ((hi m.words s.cells).v + 1).toNat
    (List.range' start (stop-start)).foldl
      (fun cur i => bindCarry m k next (run m body (tick k i cur)))
      (bindCarry m k init s)

theorem fireAgreement (slot : Option Nat) (fn : Event) (s : State SailBank) :
    compileState (fire sail slot fn s) = fire runtime slot fn (compileState s) := by
  simp only [fire, compileState, sail, runtime, widthAgreement, id_eq]
  split
  · rfl
  · generalize fn integers s.cells (lower s.bank) = result
    cases result.store <;> simp only [updateAgreement]

theorem carryAgreement (k : Nat) (f : Exprs) (s : State SailBank) :
    compileState (bindCarry sail k f s) = bindCarry runtime k f (compileState s) := by
  simp only [bindCarry, compileState, sail, runtime, widthAgreement]
  split <;> rfl

theorem tickAgreement (k i : Nat) (s : State SailBank) :
    compileState (tick k i s) = tick k i (compileState s) := by
  simp only [tick, compileState]
  split <;> rfl

theorem simulation (p : Cmd) (s : State SailBank) :
    compileState (run sail p s) = run runtime p (compileState s) := by
  induction p generalizing s with
  | skip => rfl
  | action slot f => exact fireAgreement slot f s
  | seq a b ha hb => simp only [run, hb, ha]
  | branch g a b ha hb =>
    simp only [run]
    have eq : sail.words = runtime.words := widthAgreement
    rw [eq]
    change compileState (if _ then _ else _) =
      if (g runtime.words s.cells).truth then _ else _
    split <;> first | apply ha | apply hb
  | loop k lo hi init body next ih =>
    have steps (xs : List Nat) (t : State SailBank) :
        compileState (xs.foldl
          (fun cur i => bindCarry sail k next (run sail body (tick k i cur))) t) =
        xs.foldl (fun cur i => bindCarry runtime k next (run runtime body (tick k i cur)))
          (compileState t) := by
      induction xs generalizing t with
      | nil => rfl
      | cons i rest hyp =>
        simp only [List.foldl_cons, hyp, carryAgreement, ih, tickAgreement]
    simp only [run, steps, carryAgreement]
    have eq : sail.words = runtime.words := widthAgreement
    rw [eq]
    rfl

#print axioms fireAgreement
#print axioms simulation
end NiuePay.ConcreteScalar
