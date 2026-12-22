import TerminalProgram
import SemanticsDecodeRoute
import SemanticsDecodeBody

/-! Keep the ISA, PC and opcode at the link boundary. A retry re-runs
the actual dispatch, including its signed SEE test, on the updated world. -/
namespace NiuePay.SemanticsDecode
open TopControl
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
noncomputable section

variable {α β : Type}

structure Model (α β : Type) where
  cpu : CPU α β
  machine : World α → Terminal.Machine
  read : String → Nat → String → List Nat → World α → InnerRealized.Environment α
  load : World α → Input α
  store : World α → Input α → World α
  payload : String → String → String → Nat

def Ready (m : Model α β) := ∀ j, Implements m.cpu (InnerChain.decoder j).target

def errorCode (kind : String) : Nat :=
  match kind with
  | "See" => 0 | "Undefined" => 1 | "Unpredictable" => 2
  | "ExceptionTaken" => 3 | "SError" => 4 | _ => 5

def fault (m : Model α β) (w : World α) (t : Input α) : InnerPaths.Fault → Outcome α
  | .failed _ => .outside .contract
  | .error kind arg loc =>
    .thrown (m.store w t) ⟨errorCode kind,m.payload kind arg loc⟩

def deliver (m : Model α β) (w : World α) : Event α → Outcome α
  | .invoked _ _ _ (.ok t) => .ok (m.store w t) 0 0
  | .invoked _ _ _ (.thrown t f) | .early t (.exception f) => fault m w t f
  | .early t (.out .quiet) => .ok (m.store w t) 0 0
  | .early t (.out .undefined) => .thrown (m.store w t) ⟨1,0⟩
  | .early _ (.out .assertion) | .early _ (.out (.call _)) => .outside .contract

def body (m : Model α β) (side : Bool) (isa : String) (pc word : Nat)
    (fn : String) (args : List Nat) (w : World α) : Option (Outcome α) :=
  match Terminal.lookup fn with
  | some p => some (Terminal.enter side p (if side then Terminal.cm else Terminal.sm) m.machine args w)
  | none =>
    if Fits isa word then do
      let j ← position fn
      let a := issued (m.read isa pc fn args w) isa word
      let out ← complete m.cpu a j (m.load w) side
      return deliver m w out
    else some (.outside .contract)

theorem leaves_known : leaves.all (fun name => (Terminal.lookup name).isSome) = true :=
  by decide +kernel

theorem terminals (m : Model α β) (p : Terminal.Plan) (args : List Nat) (w : World α) :
    Terminal.enter true p Terminal.cm m.machine args w =
    Terminal.enter false p Terminal.sm m.machine args w := by
  unfold Terminal.enter
  rw [Terminal.predicates]
  cases Terminal.answers Terminal.sm (m.machine w) (w.reg .cond) (w.reg .it) with
  | none => rfl
  | some a =>
    simp only [if_true,Bool.false_eq_true,if_false]
    rw [Leaves.decoder _ _ _ _ p.last]

/-- For every successful raw selection, both bodies return an outcome.
In particular neither side can fail to find the decoder, operand program
or return continuation of a well-formed call. -/
theorem bodies (all : AllGroups) (m : Model α β) (ok : Ready m)
    (isa : String) (pc word : Nat) (before after : Int) (fn : String) (xs : List Nat)
    (hit : Dispatch.decode false isa word before = (after,.call fn xs)) (w : World α) :
    ∃ out, ∀ side, body m side isa pc word fn xs w = some out := by
  unfold body
  cases h : Terminal.lookup fn with
  | some p =>
    refine ⟨Terminal.enter false p Terminal.sm m.machine xs w,fun side => ?_⟩
    cases side
    · rfl
    · exact congrArg some (terminals m p xs w)
  | none =>
    have unlisted : fn ∉ leaves := fun mem => by
      have found := List.all_eq_true.mp leaves_known fn mem
      simp [h] at found
    by_cases fits : Fits isa word
    · let a := m.read isa pc fn xs w
      obtain ⟨_,j,pos,_,entry⟩ := selectPosition all a hit unlisted fits
      obtain ⟨out,eq⟩ := complete_both m.cpu (issued a isa word) j (m.load w) entry (ok j)
      refine ⟨deliver m w out,fun side => ?_⟩
      have done := eq side
      unfold a at done
      simp [fits,pos,done]
    · exact ⟨.outside .contract,fun side => by simp [fits]⟩

def resume (m : Model α β) (side : Bool) : Resume α Dispatch.Exit :=
  fun isa pc word event w =>
    match event with
    | .call fn args => (body m side isa pc word fn args w).getD (.outside .contract)
    | .undefined _ => .thrown w ⟨1,0⟩
    | .constrained _ => .thrown w ⟨5,0⟩

def handlers (m : Model α β) (other : Handler α) (side : Bool) :=
  link Dispatch.decode (resume m side) other side

theorem handlers_eq (all : AllGroups) (m : Model α β) (ok : Ready m) (other : Handler α) :
    handlers m other true = handlers m other false := by
  funext symbol args w
  unfold handlers link
  cases instructionSet symbol with
  | none => rfl
  | some isa =>
    match args with
    | [] | [_] | _::_::_::_ => rfl
    | [pc,word] =>
      simp only [Dispatch.decode_eq]
      cases hit : Dispatch.decode false isa word w.see with
      | mk after action =>
        cases action with
        | undefined | constrained => rfl
        | call fn xs =>
          obtain ⟨out,eq⟩ := bodies all m ok isa pc word _ after fn xs hit {w with see := after}
          simp only [resume,eq]

#print axioms leaves_known
#print axioms terminals
#print axioms bodies
#print axioms handlers_eq
end
end NiuePay.SemanticsDecode
