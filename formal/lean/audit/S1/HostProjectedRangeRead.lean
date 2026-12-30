import HostProjectedRangeContract

/-! A moved slot may be empty. Only a real usize read can use its
    range, and a successful move loads the pre-move number. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

def reads (facts : Facts) (o : Schema.Operand) (n : Nat) : Bool :=
  match o with
  | .Move l | .Copy l => facts l n
  | .Const c =>
    match constant c with
    | some (.node (.number x .Usize) []) => decide (0 ≤ x ∧ x < (n : Int))
    | _ => false

theorem previous (ok : Calls.Stays i s t) (read : t.locals[i]? = some (number x .Usize)) :
    s.locals[i]? = some (number x .Usize) := by
  rcases ok _ read with hole | ⟨⟨kind,xs⟩,hit,eq,len⟩
  · contradiction
  change kind = .number x .Usize at eq
  change xs.length = 0 at len
  cases eq
  cases List.length_eq_zero_iff.mp len
  exact hit

theorem Valid.stays (h : Valid s facts) (ok : ∀ l, Calls.Stays l s t) :
    Valid t facts :=
  fun i n x pass read => h i n x pass (previous (ok i) read)

theorem limit (h : Valid s facts) (cert : reads facts o n = true)
    (read : readOperand s o = some (number x .Usize,t)) : 0 ≤ x ∧ x < (n : Int) := by
  cases o with
  | Copy l => exact h l n x cert (copied read).2
  | Move l =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨_,load,_,_,rfl,_⟩ := read
    letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
    exact h l n x cert (Goal.loadSlot load).1
  | Const v =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨_,lit,rfl,_⟩ := read
    simpa only [reads,lit,number,decide_eq_true_eq] using cert

#print axioms previous
#print axioms Valid.stays
#print axioms limit
end Makoto.S1.HostReserve.Projected.Ranges
