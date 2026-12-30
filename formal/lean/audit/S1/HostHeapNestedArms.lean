import HostHeapNestedLoop

/-! Check every switch arm once. Project the computed bounds into
    the original arm selector at any execution horizon, so selection
    still uses the existing binder, exhaustivity and ownership proofs. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Scan := Static.St → Block → Option (Static.St × Bound)
abbrev Arms := List (Static.St × Bound)

def Sound {obs : Obs} (j : Job obs) (visit : Scan) :=
  ∀ {st code u a}, visit st code = some (u,a) → Runs j st code u a

def arms (p : Schema.Program) (f : Func) (visit : Scan) (st : Static.St)
    (moved : Bool) (ty : Schema.Ty) : List SwitchArm → Option Arms
  | [] => some []
  | x::xs => do
    let start ← Static.arrive p f moved ty st x.pattern
    let result ← visit start x.body
    return result :: (← arms p f visit st moved ty xs)

def largest : Arms → Bound
  | [] => ⟨fun _ => 0,0⟩
  | (_,a)::xs =>
    let rest := largest xs
    ⟨fun n => max (a.work n) (rest.work n),max a.depth rest.depth⟩

def overhead (all : Arms) : Bound :=
  ⟨fun n => (largest all).work n + 1,(largest all).depth⟩

def switched (p : Schema.Program) (f : Func) (visit : Scan) (st : Static.St)
    (op : Schema.Operand) (choices : List SwitchArm) : Option (Static.St × Bound) := do
  guard (Calls.gentle f (.Switch op choices) = true)
  let (ty,u) ← Static.operand p f st op
  guard (Static.exhaustive p ty (choices.map (·.pattern)) = true)
  let moved := match op with | .Move _ => true | _ => false
  let all ← arms p f visit u moved ty choices
  let z ← Static.meet (all.map (·.1))
  return (z,overhead all)

def erase (n : Nat) (a : Bound) : Cost := ⟨a.work n,0,a.depth⟩
def row (n : Nat) (r : Static.St × Bound) := (r.1,erase n r.2)
def adapt (visit : Scan) (n : Nat) : Across.Scan :=
  fun _ st code => (visit st code).map (row n)

variable {p : Schema.Program} {f g : Func} {visit : Scan} {st u : Static.St}
    {op : Schema.Operand} {choices : List SwitchArm} {all : Arms} {ty : Schema.Ty}
    {moved : Bool} {a : Bound} {code : Block} {cost : Cost} {n : Nat}

theorem count (ok : adapt visit n g st code = some (u,cost)) : cost.draws ≤ cost.ticks := by
  obtain ⟨⟨v,b⟩,_,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact Nat.zero_le _

theorem selected (ok : arms p f visit st moved ty choices = some all) (n : Nat) :
    Fork.arms p (adapt visit n) f st moved ty choices = some (all.map (row n)) := by
  induction choices generalizing all with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,checked,_,body,_,rest,rfl⟩ := ok
    simp only [Fork.arms,checked,adapt,body,Option.bind_eq_bind,Option.bind_some,Option.map_some]
    have more := ih rest
    rw [more]
    rfl

theorem maximum (all : Arms) (n : Nat) :
    Fork.largest (all.map (row n)) = erase n (largest all) := by
  induction all with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨z,b⟩
    simp only [List.map_cons,row,Fork.largest,largest] at *
    rw [ih]
    rfl

theorem projected (ok : switched p f visit st op choices = some (u,a)) (n : Nat) :
    Fork.switched p (adapt visit n) f st op choices = some (u,erase n a) := by
  simp only [switched,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,quiet,_,_,tested,_,total,all,checked,_,meet,rfl,rfl⟩ := ok
  have ids : (all.map (row n)).map Prod.fst = all.map Prod.fst := by
    rw [List.map_map];rfl
  have price : Fork.overhead (all.map (row n)) = erase n (overhead all) := by
    rw [Fork.overhead,maximum];rfl
  simp only [Fork.switched,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  exact ⟨(),quiet,_,_,tested,(),total,_,selected checked n,_,by rw [ids];exact meet,rfl,price⟩

#print axioms count
#print axioms selected
#print axioms maximum
#print axioms projected
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
