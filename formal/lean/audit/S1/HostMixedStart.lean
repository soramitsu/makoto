import HostMixedWindows

/-! Read Echo's initial control and first callee from the same program
    used by the declaration and entry obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192


namespace Startup
variable {p : Schema.Program} {f g : Func} {t : Store}

def launch : StmtKind := .Call (some 0) (.Fn 8) [] []

def isLaunch : StmtKind → Bool
  | .Call (some 0) (.Fn 8) [] [] => true
  | _ => false

def fresh (g : Func) : Store :=
  ⟨List.replicate g.locals.length empty,[],[]⟩

def test (p : Schema.Program) (f g : Func) (t : Store) : Bool :=
  f.params.isEmpty && g.params.isEmpty && Calls.signature g && g.intrinsic.isNone &&
    typed p f t && typed p g (fresh g) &&
    (f.body.bind List.head?).any (fun st => isLaunch st.kind) &&
    (g.body.bind List.head?).isSome

def check (p : Schema.Program) : Bool :=
  p.fns[10]?.any fun f =>
    p.fns[8]?.any fun g => (Calls.prepare p f []).any (test p f g)

structure Shape (p : Schema.Program) (f g : Func) (t : Store) : Prop where
  caller : p.fns[10]? = some f
  callee : p.fns[8]? = some g
  ready : Calls.prepare p f [] = some t
  parent : f.params = []
  child : g.params = []
  sig : Calls.signature g = true
  localFn : g.intrinsic = none
  outer : typed p f t = true
  inner : typed p g (fresh g) = true
  initial : ∃ i span rest, f.body = some (⟨launch,i,span⟩ :: rest)
  target : ∃ st tail, g.body = some (st :: tail)

theorem hit {k : StmtKind} (ok : isLaunch k = true) : k = launch := by
  unfold isLaunch at ok
  split at ok
  · rfl
  · contradiction

theorem inspected (ok : check p = true) (caller : p.fns[10]? = some f) :
    ∃ g t, Shape p f g t := by
  simp only [check,caller,Option.any_some] at ok
  cases callee : p.fns[8]? with
  | none => simp [callee] at ok
  | some g =>
    cases prep : Calls.prepare p f [] with
    | none => simp [callee,prep] at ok
    | some t =>
      simp only [callee,prep,Option.any_some,test,Bool.and_eq_true,
        List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨pa,ch⟩,sig⟩,localFn⟩,outer⟩,inner⟩,head⟩,child⟩ := ok
      refine ⟨g,t,caller,callee,prep,pa,ch,sig,localFn,outer,inner,?_,?_⟩
      · cases code : f.body with
        | none => simp [code] at head
        | some body =>
          cases body with
          | nil => simp [code] at head
          | cons first rest =>
            obtain ⟨k,i,span⟩ := first
            simp only [code,Option.bind_some,List.head?_cons,Option.any_some] at head
            exact ⟨i,span,rest,by rw [hit head]⟩
      · cases code : g.body with
        | none => simp [code] at child
        | some body =>
          cases body with
          | nil => simp [code] at child
          | cons st tail => exact ⟨st,tail,rfl⟩

#print axioms hit
#print axioms inspected
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
