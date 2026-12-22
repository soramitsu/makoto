import BorrowCore

/-! A body can alternate local instructions and calls any number of times.
Every call has an explicit continuation. The chosen order of write-back
may depend on both the function and the statement site. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence
set_option maxHeartbeats 4000000

inductive Block where
  | done (ops : Regions.Core.Locals)
  | call (ops : Regions.Core.Locals) (site : Nat) (plan : Mixed.Plan) (rest : Block)

structure Env extends World where
  code : Nat → Block

abbrev Orders := Nat → Nat → List Loan → List Loan

def Allowed (order : Orders) := ∀ i n ls, List.Perm ls (order i n ls)

def plain : Orders := fun _ _ ls => ls

theorem ordinary : Allowed plain := fun _ _ _ => .refl _

def walk (call : Nat → Frame → Option Frame) (order : Orders) (i : Nat) :
    Block → Frame → Option Frame
  | .done xs,s => Regions.Core.run i xs s
  | .call xs n p rest,s => do
    let saved ← Regions.Core.run i xs s
    let (base,entry) ← Mixed.prepare saved p
    let out ← call p.id entry
    let resumed ← Mixed.finish {p with loans := order i n p.loans} base out .unit
    walk call order i rest resumed

def simulate (d : Env) (order : Orders) : Nat → Nat → Frame → Option Frame
  | 0,_,_ => none
  | k+1,i,s => do
    let _ ← d.lookup i
    walk (simulate d order k) order i (d.code i) s

inductive Steps (d : Env) : Nat → Proc → Block → Frame → Frame → Prop
  | done {i f xs s t} : Regions.Core.run i xs s = some t → Steps d i f (.done xs) s t
  | call {i f xs n p rest child s saved out resumed t} :
      Regions.Core.run i xs s = some saved → d.lookup p.id = some child →
      d.rank p.id < d.rank i → Checked (ctx d.toWorld f child) p saved →
      Starts d.toWorld child (arguments p saved) →
      Steps d p.id child (d.code p.id) (arguments p saved) out →
      Return p saved out resumed → Steps d i f rest resumed t →
      Steps d i f (.call xs n p rest) s t

structure Final (d : Env) (i : Nat) (f : Proc) (s t : Frame) : Prop where
  typed : Valid d.types f.slots t
  returns : Returns f.formals s t
  steps : Steps d i f (d.code i) s t

variable {d : Env} {i n : Nat} {f child : Proc} {p : Mixed.Plan}
  {s saved out t u : Frame} {block : Block} {order : Orders}

theorem Steps.walked (h : Steps d i f block s t) (perm : Allowed order)
    (le : d.rank i ≤ n) : walk (simulate d order n) order i block s = some t := by
  induction h generalizing n with
  | done ran => exact ran
  | @call i f xs site p rest child s saved out resumed t ran target small safe _ _ back _ left right =>
    have sub : simulate d order n p.id (arguments p saved) = some out := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [simulate,target,bind,Option.bind_some]
        exact left (by omega)
    simp only [walk,ran,safe.bindings.1,sub,bind,Option.bind_some,
      back.orders _ (perm i site p.loans)]
    exact right le

theorem Final.replay (run : Final d i f s t) (link : d.lookup i = some f)
    (perm : Allowed order) (le : d.rank i < n) :
    simulate d order n i s = some t := by
  cases n with
  | zero => contradiction
  | succ =>
    simp only [simulate,link,bind,Option.bind_some]
    exact run.steps.walked perm (Nat.le_of_lt_succ le)

theorem Final.unique (run : Final d i f s t) (link : d.lookup i = some f)
    (other : Final d i f s u) : u = t :=
  Option.some.inj ((other.replay link ordinary (Nat.lt_succ_self _)).symm.trans
    (run.replay link ordinary (Nat.lt_succ_self _)))

theorem walkMore {first second : Nat → Frame → Option Frame}
    (mono : ∀ i s t, first i s = some t → second i s = some t)
    (ok : walk first order i block s = some t) : walk second order i block s = some t := by
  induction block generalizing s with
  | done => exact ok
  | call xs site p rest ih =>
    obtain ⟨_,ran,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨base,entry⟩,staged,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,called,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,resumed,tail⟩ := Option.bind_eq_some_iff.mp h
    simp only [walk,ran,staged,mono _ _ _ called,resumed,bind,Option.bind_some]
    exact ih tail

theorem simulateMore {k : Nat} (ok : simulate d order n i s = some t) (le : n ≤ k) :
    simulate d order k i s = some t := by
  induction n generalizing i s t k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,link,h⟩ := Option.bind_eq_some_iff.mp ok
      simp only [simulate,link,bind,Option.bind_some]
      exact walkMore (fun _ _ _ done => ih done (Nat.le_of_succ_le_succ le)) h

theorem Final.exact (run : Final d i f s t) (link : d.lookup i = some f)
    (perm : Allowed order) (ok : simulate d order n i s = some u) : u = t := by
  have later := simulateMore ok (Nat.le_max_left n (d.rank i+1))
  exact Option.some.inj (later.symm.trans (run.replay link perm (Nat.le_max_right _ _)))

end Makoto.S1.Loans.Nested.Borrow.Sequence
