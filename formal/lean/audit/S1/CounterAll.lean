import CounterWindow
import CounterRead

/-! Both S1 programs account for every ordinary declaration. The
    shared dispatch at slot eight connects the two. The scalar machine
    may use fresh writeback orders on every dispatch, including those
    reached by the helper. -/
namespace Makoto.S1.Counter
open Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

abbrev arrayType := Schema.Ty.Array (.Struct 1) 2

theorem present {a : Value} : Typed Example.types arrayType a ↔ Present a := by
  constructor
  · intro typed
    cases typed with
    | @array _ _ xs len each =>
      match xs with
      | [a,b] =>
        obtain ⟨x,y,rfl⟩ := Example.payloadShape (each a (by simp))
        obtain ⟨u,v,rfl⟩ := Example.payloadShape (each b (by simp))
        exact ⟨x,y,u,v,rfl⟩
      | [] | [_] | _::_::_::_ => simp at len
  · rintro ⟨x,y,u,v,rfl⟩
    exact (Example.outerStart 0 x y u v).valid 0 _ _ rfl rfl

def DispatchRun (s t : State) :=
  ∃ out g b, Run (Sequence.program environment) ((Sequence.program environment).lookup 8).body
    (some (root s.heap)) (some out) (.ret .unit) g ∧ g ∧ out 0 = some b ∧ t = {s with heap := b}

theorem bridge {s t : State} (ok : Present s.heap) :
    write.run s (.ok t) ↔ DispatchRun s t := by
  rw [linked ok]
  obtain ⟨x,y,u,v,eq⟩ := ok
  obtain ⟨z,final,read,safe,_⟩ := Sequence.Demo.output x y u v
  have same : root s.heap = Example.outerInput x y u v := by
    rw [eq]
    funext i
    cases i <;> rfl
  have updated : Updated s.heap (output x y u v) := ⟨x,y,u,v,eq,rfl⟩
  unfold DispatchRun
  rw [same]
  constructor
  · rintro ⟨b,after,rfl⟩
    obtain ⟨_,w,other,⟨g,ran,truth⟩,_⟩ :=
      (Sequence.entire Sequence.Demo.covered).2.2 8 _ rfl _ (Sequence.Demo.initiated 1 x y u v)
    cases final.unique rfl other
    rw [after.unique updated]
    exact ⟨_,_,_,ran,truth,read,rfl⟩
  · rintro ⟨out,g,b,ran,_,got,rfl⟩
    obtain ⟨_,bad|⟨result,_⟩⟩ := safe _ _ _ ran
    · contradiction
    cases result
    cases Option.some.inj (got.symm.trans read)
    exact ⟨_,updated,rfl⟩

def Outcome (p : Model) (i : Nat) (s : State) (promise : State → Option Nat → Prop) :=
  let code := (p.lookup i).body
  Terminates p code s ∧
  (∃ t v g, Run p code s t (.ret v) g ∧ g ∧ promise t v) ∧
  ∀ t x g, Run p code s t x g →
    g ∧ ((∃ v, x = .ret v ∧ promise t v) ∨
      (x = .cut ∧ ∃ u v k, Observation.Fills p code s t g u (.ret v) k ∧ k ∧ promise u v))

theorem outcome {h : Shape} {n : Nat} {a : Value} (i : Nat) (s : State)
    (ok : ((program h n a).lookup i).pre s)
    (total : ((program h n a).lookup i).total = true) :
    Outcome (program h n a) i s (((program h n a).lookup i).post s) := by
  obtain ⟨correct,progress⟩ := sound h n a
  obtain ⟨term,finish⟩ := correct.total i s ok total
  refine ⟨term,finish,?_⟩
  intro t x g ran
  obtain ⟨truth,stop|returned⟩ := correct.safe i s ok t x g ran
  · cases stop
    exact ⟨truth,.inr ⟨rfl,(progress i s ok total t g ran).2⟩⟩
  · exact ⟨truth,.inl returned⟩

def startAt (n : Nat) (a : Value) : State := ⟨n,0,0,a⟩

def Counters (p : Schema.Program) (h : Shape) :=
  ∀ n, n ≤ 255 → ∀ a, Typed p.types arrayType a →
    let P := program h n a
    Correct P ∧ Observation.Progress P ∧
    Outcome P 9 (startAt n a) (ensure n a) ∧
    (0 < n → Outcome P 10 (startAt n a)
      (fun t v => Reply (startAt n a) t ∧ v = some (n-1)))

structure Checked (p : Schema.Program) (fuel : Nat) (h : Shape) : Prop where
  decoded : ∃ f g main body, p.fns[9]? = some f ∧ p.fns[10]? = some g ∧
    p.fns[11]? = some main ∧ f.body = some body ∧ Read.supports p f g main = true ∧
    Read.parse fuel f.locals.length body = some h
  covered : ∀ i, 5 ≤ i → i < p.fns.length → i ∈ positions ∨ i = 9 ∨ i = 10
  exactGraph : Sequence.graph (project p) = some (Sequence.Demo.series 1)
  typed : p.types = Example.types
  sequence : Sequence.Entire environment
  progress : Observation.Progress (Sequence.program environment)
  all : Borrowers p
  main : ∃ q, environment.lookup 9 = some q ∧ Sequence.Conclusion environment 9 q (fun _ => none)
  calls : ∀ s t, Present s.heap → (write.run s (.ok t) ↔ DispatchRun s t)
  scalar : Counters p h
  inner : ∀ (m : Model) s t x g, conserved s →
      (Run m original s t x g → ∃ f, Run m single s t x f ∧ (g ↔ f)) ∧
      (Run m single s t x g → ∃ f, Run m original s t x f ∧ (g ↔ f))

theorem checked {fuel : Nat} {p : Schema.Program} {h : Shape} (ok : Read.check fuel p = some h) :
    Checked p fuel h := by
  have decoded := Read.decoded ok
  obtain ⟨f,g,main,body,_,_,_,_,supported,_⟩ := decoded
  have graph := (Bool.and_eq_true_iff.mp supported).2
  obtain ⟨read,entire,prog,each⟩ := borrowers graph
  have types : p.types = Example.types := by
    simp only [Sequence.graph,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,_,_,_,eq⟩ := read
    exact congrArg Sequence.Graph.types eq
  have length : p.fns.length = 12 := by
    simp only [Read.supports,Read.prelude,Bool.and_eq_true,beq_iff_eq] at supported
    exact supported.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨Read.decoded ok,?_,read,types,entire,prog,each,entryPoint,
    fun _ _ => bridge,?_,fun _ _ _ _ _ live => ⟨unroll live,roll live⟩⟩
  · intro i ge lt
    simp [positions]
    omega
  · intro n fit a typed
    rw [types] at typed
    have valid := present.mp typed
    exact ⟨(sound h n a).1,(sound h n a).2,
      outcome 9 _ (show entry n a (startAt n a) from ⟨rfl,fit,rfl,valid⟩) rfl,
      fun pos => outcome 10 _ (show stepFn.pre (startAt n a) from ⟨pos,fit,valid⟩) rfl⟩

#print axioms bridge
#print axioms checked
end Makoto.S1.Counter
