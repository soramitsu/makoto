import HostProjectedCalleeFlow

/-! Generate return equations and discharge bounds on the same
    control traversal. Check both outcomes unless the control rule has
    excluded a true test. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {α : Type} (T : Lengths.Tracker α) {facts : α × Stack}
    {paths : List Post.Path} {b : Bool}

abbrev Visit (α : Type) := Config Window → Option Nat → (α × Stack) → Option (List Post.Path)

def follow (p : Schema.Program) (f : Func) (c : Config Window) (hint : Option Nat)
    (facts : α × Stack) (visit : Visit α) (b : Bool) : Option (List Post.Path) :=
  let event := next p c b
  match event.status with
  | .running => visit event.state (carry p hint c.live.stack) (nextFacts T p facts c.live.stack)
  | .returned => if f.ensures.isEmpty then some [] else (Post.target facts.2.active c.live.stack).map (fun x => [x])
  | _ => none

def generate (p : Schema.Program) (f : Func) : Nat → Visit α
  | 0,_,_,_ => none
  | n+1,c,hint,facts => do
    guard (guardAt T p f c facts)
    let visit := follow T p f c hint facts (generate p f n)
    let left ← visit false
    let test ← choices hint c.live.stack
    let others := if test then visit true else some []
    let right ← others
    return left ++ right

theorem selected (made : generate T p f (n+1) c hint facts = some paths)
    (allowed : b = true → choices hint c.live.stack = some true) :
    guardAt T p f c facts = true ∧ ∃ ys,
      follow T p f c hint facts (generate T p f n) b = some ys ∧ ys ⊆ paths := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Static.guarded] at made
  obtain ⟨_,checked,lo,left,test,choice,hi,right,rfl⟩ := made
  refine ⟨checked,?_⟩
  cases b with
  | false => exact ⟨lo,left,fun _ mem => List.mem_append_left _ mem⟩
  | true =>
    cases choice.symm.trans (allowed rfl)
    exact ⟨hi,right,fun _ mem => List.mem_append_right _ mem⟩

theorem running (made : generate T p f (n+1) c hint facts = some paths)
    (allowed : b = true → choices hint c.live.stack = some true)
    (active : (next p c b).status = .running) :
    ∃ ys, generate T p f n (next p c b).state (carry p hint c.live.stack)
      (nextFacts T p facts c.live.stack) = some ys ∧ ys ⊆ paths := by
  obtain ⟨_,ys,enter,sub⟩ := selected T made allowed
  exact ⟨ys,by simpa [follow,active] using enter,sub⟩

theorem finished (made : generate T p f (n+1) c hint facts = some paths)
    (done : (next p c false).status = .returned) :
    f.ensures = [] ∨ ∃ path ∈ paths, Post.target facts.2.active c.live.stack = some path := by
  obtain ⟨_,ys,enter,sub⟩ := selected T (b := false) made (by simp)
  simp only [follow,done] at enter
  split at enter
  · exact .inl (List.isEmpty_iff.mp ‹_›)
  simp only [Option.map_eq_some_iff] at enter
  obtain ⟨path,hit,rfl⟩ := enter
  exact .inr ⟨path,sub (List.mem_singleton_self _),hit⟩

#print axioms selected
#print axioms running
#print axioms finished
end Makoto.S1.HostReserve.Projected.Callee
