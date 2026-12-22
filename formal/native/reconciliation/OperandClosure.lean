import ScalarChecked
import ExecutionWrites
import ExecutionDimensions
import ExecutionHelpers

/-!
Coordinate-wise composition at a normally reached execution call. The input
word, state, entry predicates and external replies are shared. The prefix
for each local ends at its *read*, which may precede the eventual call.
-/
namespace NiuePay.OperandClosure
open ExecutionOperands ExecutionWrites ExecutionHelpers
set_option autoImplicit false

structure Local (s : Frame) (last : Nat) where
  history : Trace
  ready : (!history.gated || s.passed) = true
  before : history.events.length ≤ last+1

variable {s : Frame} {n : Nat}

def ordinal (p : Local s n) (c : Bool) : Fin (n+1) :=
  let i := ((observe s c p.history).map Prod.fst).getD 0
  ⟨i % (n+1), Nat.mod_lt _ (by omega)⟩

/-- Neither the default nor wraparound is used, even on a strict prefix. -/
theorem read_local (p : Local s n) :
    ∃ j v, j < p.history.events.length ∧ ∀ c,
      observe s c p.history = some (j,v) ∧ (ordinal p c).val = j := by
  obtain ⟨j,v,h,w⟩ := terminal s p.history p.ready
  refine ⟨j,v,h,fun c => ⟨w c,?_⟩⟩
  simp [ordinal,w c,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h p.before)]

theorem early_read (p : Local s n) (early : p.history.events.length = 1) (c : Bool) :
    (ordinal p c).val = 0 := by
  obtain ⟨j,_,bound,h⟩ := read_local p
  rw [(h c).2]
  omega

structure Context where
  frame : Frame
  locals : String → (last : Nat) → Option (Local frame last)
  tables : Tables
  state : State
  sameWord : state.opcode = frame.word
  thumb : Bool
  it : BitVec 8
  simd : BitVec 1 → BitVec 4 → BitVec 8 → BitVec 64

def inputs (x : Context) (c : Bool) : Scalar.Inputs :=
  ⟨x.frame.word,fun name m => match x.locals name m with
    | none => 0
    | some p => ordinal p c,
   x.thumb,x.it,x.simd⟩

theorem selectors (x : Context) : inputs x true = inputs x false := by
  unfold inputs
  congr 1
  funext name m
  cases x.locals name m with
  | none => rfl
  | some p =>
    obtain ⟨_,_,_,h⟩ := read_local p
    exact Fin.ext ((h true).2.trans (h false).2.symm)

def normal : ExecutionHelpers.Result → Prop
  | .assertion | .reserved | .invalidWidth => False
  | _ => True

inductive Entry (x : Context) where
  | base (slot : Slot) (closed : slot ≠ .other)
  | scalar (shape : Scalar.Shape)
      (ok : Scalar.passes (inputs x false) shape.guard = some true)
  | writes (trace : Trace) (ready : (!trace.gated || x.frame.passed) = true)
  | helper (r : Rule) (ok : valid x.tables r)
      (ready : normal (run false x.tables x.state emittedChoice r))
  | dimension (e : Int) (a : ExecutionDimensions.Arm)
      (size : e ∈ ExecutionDimensions.sizes) (ok : a.valid e)

def argument : ExecutionHelpers.Result → Option Scalar.Arg
  | .supplied v => some v
  | _ => none

variable {x : Context}

def get (c : Bool) : Entry x → Option Scalar.Arg
  | .base a _ => if c then target x.frame.word () a else some (source x.frame.word () a)
  | .scalar shape ok =>
    if c then (shape.run (inputs x true) (by rw [selectors]; exact (Scalar.domain _ _).mp ok)).dst
    else some (shape.run (inputs x false) ((Scalar.domain _ _).mp ok)).src
  | .writes t _ => (observe x.frame c t).map Prod.snd
  | .helper r _ _ => argument (run c x.tables x.state emittedChoice r)
  | .dimension e a _ _ =>
    if c then Argument.number <$> a.output e
    else some (.number (ExecutionDimensions.formula a.length e))

theorem success (a : Entry x) : ∃ v, get false a = some v ∧ get true a = some v := by
  cases a with
  | base a _ => exact ⟨_,rfl,one_slot x.frame.word () () a (fun _ => rfl)⟩
  | scalar shape ok =>
    refine ⟨_,rfl,?_⟩
    simp only [get, ↓reduceIte, selectors]
    exact Scalar.exact_value _ _ _
  | writes t ready =>
    obtain ⟨_,v,_,h⟩ := terminal x.frame t ready
    exact ⟨v,by simp [get,h],by simp [get,h]⟩
  | dimension e a size ok =>
    exact ⟨_,rfl,by simp [get,(ExecutionDimensions.output_eq e size a ok).2.1]⟩
  | helper r ok ready =>
    have h := complete x.tables x.state r emittedChoice ok
    simp only [get,selected_eq x.tables x.tables rfl]
    cases hr : run false x.tables x.state emittedChoice r <;> simp_all [normal,argument]

def call (c : Bool) : List (Entry x) → Option (List Scalar.Arg)
  | [] => some []
  | a :: tail => do
      let v ← get c a
      let rest ← call c tail
      return v :: rest

theorem ordered_call (row : List (Entry x)) :
    ∃ args, args.length = row.length ∧ ∀ c, call c row = some args := by
  induction row with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨v,h,k⟩ := success a
    obtain ⟨args,len,hr⟩ := ih
    exact ⟨v::args,by simp [len],fun c => by cases c <;> simp [call,h,k,hr]⟩

#print axioms read_local
#print axioms early_read
#print axioms selectors
#print axioms success
#print axioms ordered_call
end NiuePay.OperandClosure
