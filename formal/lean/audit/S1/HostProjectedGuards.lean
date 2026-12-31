import HostProjectedEntry

/-! An independent, finite check of run-time index arguments. Look only
    through the last subscript guard. Before it, visit both possible heap
    decisions at reservations, and just one branch at ordinary instructions.
    The caller supplies no grant trace or successful execution. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

def bound (k : StmtKind) : Bool :=
  match k with
  | .BoundsCheck .. => true
  | _ => false

def legal (m : HostBox.Memory obs) : StmtKind → Bool
  | .BoundsCheck _ o q =>
    match readOperand m.host.calls.live.store o with
    | some (.node (.number i .Usize) [],t) =>
      (rowAt t q).any fun w => decide (0 ≤ i ∧ i < (w.hi-w.lo : Nat))
    | _ => false
  | _ => true

def visit (p : Schema.Program) (m : HostBox.Memory obs) (k : StmtKind)
    (later : HostBox.Memory obs → Bool) (yes : Bool) :=
  match perform (fun _ => yes) p m k with
  | .ok d => later d.data
  | .error _ => false

def guards (p : Schema.Program) : Block → HostBox.Memory obs → Bool
  | [],_ => true
  | stmt::tail,m =>
    let branch := visit p m stmt.kind (guards p tail)
    legal m stmt.kind &&
      (!(tail.any fun a => bound a.kind) || (branch false && (!extra stmt.kind || branch true)))

theorem inside (ok : legal m k = true) : ¬ BadIndex m k := by
  rintro ⟨_,_,_,rfl,i,t,w,read,row,wrong⟩
  simp [legal,read,row,number,wrong] at ok

theorem decision (ok : advance p f st k = some u)
    (oracle : Heap.Oracle) (m : HostBox.Memory obs) :
    perform oracle p m k = perform (fun _ => extra k && oracle m.next) p m k := by
  unfold advance at ok
  split at ok
  · rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,projected,⟨r,w⟩,pass,rfl⟩ := ok
    simp only [perform,projected,(checked pass).marked.1,Bool.true_and,if_true]
  cases k <;> try rfl
  rename_i no
  exact False.elim (no _ _ _ _ rfl)

theorem later {stmt : Schema.Stmt} {oracle : Heap.Oracle}
    (ok : advance p f st stmt.kind = some u)
    (checked : guards p (stmt::code) m = true)
    (left : (code.any fun a => bound a.kind) = true)
    (ran : perform oracle p m stmt.kind = .ok {data := z}) :
    guards p code z = true := by
  simp only [guards,left,Bool.not_true,Bool.false_or,Bool.and_eq_true] at checked
  have pass : visit p m stmt.kind (guards p code) (extra stmt.kind && oracle m.next) = true := by
    cases take : extra stmt.kind && oracle m.next with
    | false => exact checked.2.1
    | true =>
      have yes := (Bool.and_eq_true_iff.mp take).1
      simpa [yes] using checked.2.2
  rw [decision ok] at ran
  unfold visit at pass
  rw [ran] at pass
  exact pass

#print axioms inside
#print axioms decision
#print axioms later
end Makoto.S1.HostReserve.Projected
