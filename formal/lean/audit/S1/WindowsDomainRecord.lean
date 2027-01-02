import WindowsDomainAll

/-! An ordered transcript carries the argument tuple and every obligation
    from both returns. Recording retains false obligations. Replay also
    checks their validity, computing each invocation only once. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full Invocation
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Evidence where
  args : Tuple
  grant : List Goal.Obligation
  refusal : List Goal.Obligation

instance : DecidableEq Evidence := by
  let _ : DecidableEq Goal.Obligation := sameObligation
  intro a b
  cases a
  cases b
  rw [Evidence.mk.injEq]
  infer_instance

def collect (k : Plan) (q : Request) (validate : Bool) (xs : Tuple) : Option Evidence := do
  let a ← row k q xs
  guard (!validate || Invocation.accepts {q with args := xs} a)
  return ⟨xs,a.grant,a.refusal⟩

def record (k : Plan) (q : Request) : Option (List Evidence) :=
  k.inputs.mapM (collect k q false)

def replay (bs : List UInt8) (q : Request) (limit : Nat) (es : List Evidence) : Option Plan := do
  let k ← prepare bs q.depth limit
  let recomputed ← k.inputs.mapM (collect k q true)
  guard (recomputed = es)
  return k

variable {k : Plan} {q : Request} {xs : Tuple} {ys : List Tuple} {e : Evidence} {es : List Evidence}

theorem collectIff :
    collect k q true xs = some e ↔ checkOne k q xs = true ∧ collect k q false xs = some e := by
  unfold collect checkOne
  cases row k q xs with
  | none => simp
  | some a =>
    simp [Option.bind_eq_some_iff,Calls.guarded]

theorem fused :
    ys.mapM (collect k q true) = some es ↔
      ys.all (checkOne k q) = true ∧ ys.mapM (collect k q false) = some es := by
  induction ys generalizing es with
  | nil => simp
  | cons x ys ih =>
    cases es <;> simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.cons.injEq,List.all_cons,Bool.and_eq_true,
      collectIff,ih] <;> simp [and_assoc,and_comm,and_left_comm]

theorem regular (ok : ys.mapM (collect k q false) = some es) :
    es.map Evidence.args = ys ∧ ∀ e ∈ es, ∃ a,
      row k q e.args = some a ∧ e.grant = a.grant ∧ e.refusal = a.refusal := by
  induction ys generalizing es with
  | nil =>
    cases Option.some.inj ok
    simp
  | cons x ys ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨e,hit,es,more,rfl⟩ := ok
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨a,first,_,_,rfl⟩ := hit
    obtain ⟨keys,tail⟩ := ih more
    refine ⟨by simp [keys],?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst e
      exact ⟨a,first,rfl,rfl⟩
    exact tail e rest

#print axioms collectIff
#print axioms fused
#print axioms regular
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
