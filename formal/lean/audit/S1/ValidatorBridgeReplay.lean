import ValidatorBridgeJoinOuter

/-! Recheck ordered validator observations against the original body
    and recover the static acceptance decision. Neither accepted
    programs nor a trusted list of function indices are inputs. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def rule : Scope → Route
  | .ordinary => .ordinary Ordinary.rule
  | .host ids => .host ids.contains

structure Frame where
  slot : Nat
  first : Flow.Init
  exits : List Nested.Event

def examine (p : Schema.Program) (n : Nat) (scope : Scope) (i : Nat) : Option Frame := do
  let f ← p.fns[i]?
  guard (Calls.declared p f)
  let body ← f.body
  let r := rule scope
  let (first,exits) ← Nested.review p f (r.action p f) (Nested.marked p f r) n body
  return ⟨i,first,exits⟩

variable {p : Schema.Program} {n i : Nat} {scope : Scope} {frame : Frame}
    {ids : List Nat} {frames : List Frame}

theorem passed (ok : examine p n scope i = some frame) :
    frame.slot = i ∧ ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
      acceptsAt p f (rule scope) n = true ∧
      Nested.report p f ((rule scope).action p f) (Nested.marked p f (rule scope)) n code =
        some (frame.first,frame.exits) := by
  simp only [examine,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Prod.exists,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,index,_,decl,body,has,x,es,run,rfl⟩ := ok
  refine ⟨rfl,f,body,index,has,?_,(Nested.reviewed.mp run).1⟩
  obtain ⟨_,_,_,logged,_,_⟩ := Nested.recovered run
  change Observation.traceWith (visit p f (rule scope)) n body (Static.begin f) = _ at logged
  simp only [acceptsAt,decl,has,walk,← Observation.projected,logged,Option.map_some,Bool.and_self]

theorem indexed (ok : ids.mapM (examine p n scope) = some frames) :
    frames.map Frame.slot = ids ∧
      ∀ x ∈ frames, examine p n scope x.slot = some x := by
  induction ids generalizing frames with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons head tail ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,one,xs,many,rfl⟩ := ok
    obtain ⟨slots,items⟩ := ih many
    have atHead := (passed one).1
    refine ⟨by rw [List.map_cons,slots,atHead],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|rest
    · rw [atHead]; exact one
    exact items y rest

theorem inspected (ok : ids.mapM (examine p n scope) = some frames) (mem : i ∈ ids) :
    ∃ f, p.fns[i]? = some f ∧ acceptsAt p f (rule scope) n = true := by
  obtain ⟨same,runs⟩ := indexed ok
  rw [← same] at mem
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,f,_,index,_,pass,_⟩ := passed (runs x inside)
  exact ⟨f,index,pass⟩

/-- Reconstruct the ordinary check for all functions, including
    functions without a body, and the host check for every selected
    function with its actual call restriction. -/
theorem accepted (shape : !(entries p scope).isEmpty && decide (entries p scope).Nodup)
    (ok : (entries p scope).mapM (examine p n scope) = some frames) :
    Interprocedural.checked p n scope = true := by
  cases scope with
  | ordinary =>
    refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp shape).1,List.all_eq_true.mpr ?_⟩
    intro f mem
    obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp mem
    cases body : f.body with
    | none => simp
    | some code =>
      have atBody : j ∈ bodies p := bodySlot.mpr ⟨f,code,index,body⟩
      obtain ⟨g,find,valid⟩ := inspected ok atBody
      rw [index] at find
      cases find
      exact Bool.or_eq_true_iff.mpr (.inr valid)
  | host slots =>
    refine Bool.and_eq_true_iff.mpr ⟨shape,List.all_eq_true.mpr ?_⟩
    intro j mem
    exact (Option.any_eq_true ..).mpr (inspected ok mem)

#print axioms passed
#print axioms indexed
#print axioms inspected
#print axioms accepted
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
