import BorrowRestore

/-! Any number of ranked tail calls. Admission only traverses inputs.
It does not evaluate a return or attempt a restoration. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

structure Proc where
  slots : Slots
  formals : List Loan
  parameters : List Nat
  positive : List Nat
  setup : Regions.Core.Locals
  tail : Option (Nat × Mixed.Plan)

structure World where
  types : Table
  lookup : Nat → Option Proc
  rank : Nat → Nat

def ctx (d : World) (f child : Proc) : Context := ⟨d.types,f.slots,child.slots⟩

def available (f : Proc) (s : Frame) :=
  f.parameters.all (fun i => (s i).isSome) &&
    f.positive.all fun i =>
      match s i with
      | some (.array (_::_)) => true
      | _ => false

def pass (d : World) : Nat → Nat → Frame → Bool
  | 0,_,_ => false
  | n+1,i,s =>
    match d.lookup i with
    | none => false
    | some f =>
      available f s &&
      match scan d.types f.slots f.formals f.setup s with
      | none => false
      | some saved =>
        match f.tail with
        | none => true
        | some (_,p) =>
          match d.lookup p.id with
          | none => false
          | some child =>
            decide (d.rank p.id < d.rank i) && targets (ctx d f child) p saved &&
              protects f.formals p && matchesFormals p.loans child.formals &&
              p.formals.all (fun j => child.parameters.contains j) &&
              pass d n p.id (arguments p saved)

/-- Independent source domain. Exactly the formal slots are occupied,
and positive-length declarations hold. No admission tests appear here. -/
structure Starts (d : World) (f : Proc) (s : Frame) : Prop where
  valid : Valid d.types f.slots s
  live : ∀ i ∈ f.parameters, ∃ v, s i = some v
  vacant : ∀ i, i ∉ f.parameters → s i = none
  positive : ∀ i ∈ f.positive, ∃ x xs, s i = some (.array (x::xs))

def Admitted (d : World) (i : Nat) (f : Proc) (s : Frame) :=
  Starts d f s ∧ ∃ n, pass d n i s = true

theorem availableFromPass {d : World} {i n : Nat} {s : Frame} {f : Proc}
    (lookup : d.lookup i = some f) (ok : pass d n i s = true) : available f s = true := by
  cases n with
  | zero => contradiction
  | succ =>
    rw [pass,lookup] at ok
    exact (Bool.and_eq_true_iff.mp ok).1

theorem childStart {d : World} {f child : Proc} {p : Mixed.Plan} {s : Frame} {n : Nat}
    (lookup : d.lookup p.id = some child) (check : Checked (ctx d f child) p s)
    (valid : Valid d.types child.slots (arguments p s))
    (covered : p.formals.all (fun j => child.parameters.contains j) = true)
    (ok : pass d n p.id (arguments p s) = true) :
    Starts d child (arguments p s) := by
  obtain ⟨live,positive⟩ := Bool.and_eq_true_iff.mp (availableFromPass lookup ok)
  refine ⟨valid,fun i mem => Option.isSome_iff_exists.mp (List.all_eq_true.mp live i mem),?_,?_⟩
  · intro i miss
    exact check.bindings.2.untouched i
      (fun mem => miss (by simpa using List.all_eq_true.mp covered i mem))
  · intro i mem
    have h := List.all_eq_true.mp positive i mem
    split at h
    · exact ⟨_,_,‹_›⟩
    · contradiction

/-- Every link records the independently staged arguments, the local
type and alias checks, the callee trace, transfer of moved slots,
and the actual nested write-back with all its orders and readbacks. -/
inductive History (d : World) : Nat → Frame → Frame → Prop
  | done {i f s t} : d.lookup i = some f → available f s = true →
      Regions.Core.run i f.setup s = some t → f.tail = none → History d i s t
  | call {i f child n p s saved out t} : d.lookup i = some f → available f s = true →
      Regions.Core.run i f.setup s = some saved → f.tail = some (n,p) →
      d.lookup p.id = some child → d.rank p.id < d.rank i →
      Checked (ctx d f child) p saved →
      Valid d.types child.slots (arguments p saved) →
      History d p.id (arguments p saved) out →
      Return p saved out t → History d i s t

structure Result (d : World) (i : Nat) (f : Proc) (s t : Frame) : Prop where
  typed : Valid d.types f.slots t
  returns : Returns f.formals s t
  trace : History d i s t

abbrev Order := Nat → List Loan → List Loan

def Permutes (order : Order) := ∀ i ls, List.Perm ls (order i ls)

/-- Separate interpreter. Calls use actual staging and the chosen
restoration order. There are no admission or precondition tests. -/
def interpret (d : World) (order : Order) : Nat → Nat → Frame → Option Frame
  | 0,_,_ => none
  | fuel+1,i,s => do
    let f ← d.lookup i
    let saved ← Regions.Core.run i f.setup s
    match f.tail with
    | none => return saved
    | some (_,p) =>
      let (base,entry) ← Mixed.prepare saved p
      let out ← interpret d order fuel p.id entry
      Mixed.finish {p with loans := order i p.loans} base out .unit

variable {d : World} {i k n : Nat} {f : Proc} {s t u : Frame}

theorem History.replay (h : History d i s t) :
    ∃ depth, ∀ fuel ≥ depth, ∀ order, Permutes order →
      interpret d order fuel i s = some t := by
  induction h with
  | done lookup _ ran leaf =>
    refine ⟨1,?_⟩
    intro fuel le order _
    cases fuel with
    | zero => contradiction
    | succ => simp [interpret,lookup,ran,leaf]
  | @call i f child n p s saved out t lookup _ ran tail _ _ check _ _ finished ih =>
    obtain ⟨depth,replay⟩ := ih
    refine ⟨depth+1,?_⟩
    intro fuel le order perm
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have eq := replay fuel (Nat.le_of_succ_le_succ le) order perm
      simp only [interpret,lookup,ran,tail,check.bindings.1,eq,bind,Option.bind_some]
      exact finished.orders _ (perm _ _)

theorem History.unique (h : History d i s t) (k : History d i s u) : t = u := by
  obtain ⟨a,left⟩ := h.replay
  obtain ⟨b,right⟩ := k.replay
  have identity : Permutes (fun _ loans => loans) := fun _ _ => .refl _
  exact Option.some.inj ((left (max a b) (Nat.le_max_left _ _) _ identity).symm.trans
    (right (max a b) (Nat.le_max_right _ _) _ identity))

theorem moreFuel {order : Order} (ok : interpret d order n i s = some t) (le : n ≤ k) :
    interpret d order k i s = some t := by
  induction n generalizing i s t k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨f,lookup,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨saved,ran,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [interpret,lookup,ran,bind,Option.bind_some]
      cases tail : f.tail with
      | none => rw [tail] at h; exact h
      | some c =>
        obtain ⟨site,p⟩ := c
        rw [tail] at h
        obtain ⟨⟨base,entry⟩,start,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨out,ret,done⟩ := Option.bind_eq_some_iff.mp h
        simp only [start,ih ret (Nat.le_of_succ_le_succ le),Option.bind_some]
        exact done

theorem History.exact {order : Order} (h : History d i s t)
    (permutation : Permutes order) (ok : interpret d order n i s = some u) : u = t := by
  obtain ⟨depth,replay⟩ := h.replay
  exact Option.some.inj ((moreFuel ok (Nat.le_max_left n depth)).symm.trans
    (replay _ (Nat.le_max_right n depth) order permutation))

end Makoto.S1.Loans.Nested.Borrow
