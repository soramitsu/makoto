import HostProjectedGoalOrigins

/-! Map each live logical origin to a parameter of the original
    caller. Follow both fetch states and runtime loop tests. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

def Valid (args : List Full.Value) (s : Store) (env : Lengths.Origin) : Prop :=
  ∀ i j, env i = some j → (s.locals[i]?).map Goal.image = some (Goal.inputs args j)

def initial (f : Func) : Lengths.Origin := fun i => if i < f.params.length then some i else none

theorem beginAt (ok : Calls.prepare p f args = some s) : Valid args s (initial f) := by
  obtain ⟨rfl,len,_⟩ := Calls.prepared ok
  intro i j fact
  unfold initial at fact
  split at fact <;> try contradiction
  rename_i good
  cases fact
  have bound : i < args.length := by rwa [len]
  simp only [Goal.inputs,List.getElem?_append_left bound,List.getElem?_eq_getElem bound,
    Option.map_some,Option.getD_some]

def pull (env src : Lengths.Origin) : Lengths.Origin := fun i => (src i).bind env

theorem transfer (held : Valid args s env) (old : Back s t src) : Valid args t (pull env src) := by
  intro i j fact
  obtain ⟨l,left,right⟩ := Option.bind_eq_some_iff.mp fact
  exact (old i l left).trans (held l j right)

def testing (o : Schema.Operand) : Lengths.Origin :=
  fun i => if i ∈ Calls.moved o then none else some i

theorem test (ok : (engine obs oracle).branch m o = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (testing o) := by
  obtain ⟨_,ran,_,eq⟩ := source (m := m) (x := Calls.branch m.host.calls o) ok
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,hit,rfl⟩ := ran
  simp only [Full.branch,bindOk,mustOk] at hit
  obtain ⟨_,read,rest⟩ := hit
  split at rest <;> try contradiction
  cases rest
  intro i j fact
  unfold testing at fact
  split at fact <;> try contradiction
  rename_i apart
  cases fact
  rw [eq]
  exact congrArg (Option.map Goal.image) (Calls.operandSame apart read).2

def advance (p : Schema.Program) (env : Lengths.Origin) : Spine Window → Lengths.Origin
  | .block w :: _ =>
    match machine.fetch w with
    | some (stmt,_) => pull env (origin p stmt.kind)
    | none => env
  | .loop l .head _ :: _ => pull env (testing l.cond)
  | _ => env

theorem step (held : Valid args m.host.calls.live.store env)
    (ok : effectAt machine (engine obs oracle) p root m stack = .ok d) :
    Valid args d.data.host.calls.live.store (advance p env stack) := by
  cases stack with
  | nil => contradiction
  | cons phase tail =>
    cases phase with
    | loop l st first =>
      cases st with
      | head => exact transfer held (test (oracle := oracle) (o := l.cond) ok)
      | top | body => cases ok; exact held
    | block w =>
      cases found : machine.fetch w with
      | none =>
        rw [effectAt,found] at ok
        cases ok
        simpa [advance,found] using held
      | some pair =>
        rw [effectAt,found] at ok
        simp only [advance,found]
        exact transfer held (back (op := pair.1.kind) (oracle := oracle) ok)

#print axioms beginAt
#print axioms transfer
#print axioms test
#print axioms step
end Makoto.S1.HostReserve.Projected.Post
