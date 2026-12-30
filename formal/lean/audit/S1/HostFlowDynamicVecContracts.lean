import HostFlowDynamicVecRun
import HostFlowDynamicHeapSource

/-! Generate ordinary questions at a logical array of length zero.
    Only the result annotation under the length projection changes.
    The runtime signature, body, arguments and preconditions stay put.
    The representation proof uses the empty contents of the actual return. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticVec
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def scalar (f : Func) : Schema.Spec → Bool
  | ⟨.Int text,.MathInt,_⟩ => text.toInt?.isSome
  | ⟨.IntMin _,.MathInt,_⟩ | ⟨.IntMax _,.MathInt,_⟩ => true
  | ⟨.Lift ⟨.Local i,.Int t,_⟩,.MathInt,_⟩ =>
    decide (i < f.params.length) && f.locals[i]?.any fun l => decide (l.ty = .Int t)
  | _ => false

def comparison : SpecBinOp → Bool
  | .Eq | .Ne | .Lt | .Le | .Gt | .Ge => true
  | _ => false

def lower (f : Func) (t : Schema.Ty) (c : Clause) : Option Clause :=
  match c.prop with
  | ⟨.Binary op ⟨.SeqLen ⟨.View ⟨.Result,.Vec a,sa⟩,.Seq b,sb⟩,.MathInt,sl⟩ rhs,.Bool,s⟩ => do
    guard (a = t ∧ b = t ∧ comparison op = true ∧ scalar f rhs = true)
    let result : Schema.Spec := ⟨.Result,.Array t 0,sa⟩
    let view : Schema.Spec := ⟨.View result,.Seq b,sb⟩
    let length : Schema.Spec := ⟨.SeqLen view,.MathInt,sl⟩
    return {c with prop := ⟨.Binary op length rhs,.Bool,s⟩}
  | _ => none

def projected (f : Func) (t : Schema.Ty) (cs : List Clause) :=
  {f with ret := .Array t 0,ensures := cs}

def questions (p : Schema.Program) (f : Func) : Option (List Obligation) := do
  let .Vec t := f.ret | none
  let cs ← f.ensures.mapM (lower f t)
  HeapAudit.questions p (projected f t cs)

variable [Meaning] {p : Schema.Program} {f : Func} {t : Schema.Ty} {args : List Full.Value}
    {v : Full.Value} {gs : List Obligation} {c d : Clause}

theorem same (ok : lower f t c = some d) (ρ : Goal.View) :
    mean p ρ c.prop = mean p ρ d.prop := by
  unfold lower at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  rename_i h _ _
  rw [h]
  simp only [mean]

theorem entails (ok : questions p f = some gs) (good : ∀ g ∈ gs, g.Valid p)
    (typed : Static.Admissible p f args) (req : Requires p f args)
    (out : Elements.OnlyStorage v) (s : Store) : Promises p f args s v := by
  unfold questions at ok
  split at ok <;> try contradiction
  rename_i t _
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨cs,all,check⟩ := ok
  have typed' : Static.Admissible p (projected f t cs) args :=
    ⟨typed.count,typed.typed,typed.live,typed.distinct⟩
  have pre : Requires p (projected f t cs) args := req
  have empty : Static.Has p false (projected f t cs).ret (.node .array []) :=
    .array (xs := []) (by simp)
  have post := HeapAudit.entails check good typed' pre empty s
  intro c mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨d,atSlot,equation⟩ := (Discharged.indexed all).indexed i _ hit
  obtain ⟨_,_,rfl⟩ := out
  rw [same equation]
  simpa only [finals,exclusive,projected,image,label,Option.getD_some] using post d (List.mem_of_getElem? atSlot)

#print axioms same
#print axioms entails
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit
