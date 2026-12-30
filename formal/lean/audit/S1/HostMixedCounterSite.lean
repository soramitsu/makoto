import HostMixedWrapThird

/-! Use the existing counter decoder on the listener's actual body.
    The ordinary and shared slots must match the generic constructor
    and the caller must have both thread and allocation effects. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace FirstWrap.Counter
open Offset.Alone
variable {j : Constructor.Request} {d₀ : Driver obs} {w : Schema.Func} {v₀ : Node obs}

def checked (p : Schema.Program) :=
  acceptsOption p && (counterCode p).isSome &&
    (p.fns[23]?.any fun g => g.requires.isEmpty) &&
    (p.fns[33]?.any fun w =>
      EchoShared.matchesRecord p 33 EchoShared.atomic (spelling w) .SharedTryNew) &&
    Raw.Full.fits p false 64 (.Int .U64) (EchoCounter.word 0)

structure Layout (p : Schema.Program) (r : Sample obs) (x : Second obs) (q : Plan)
    (g w : Schema.Func) : Prop where
  options : acceptsOption p = true
  maker : p.fns[23]? = some g
  packer : p.fns[33]? = some w
  plain : g.body = none
  bare : w.body = none
  builtin : g.name.modName = "@builtin"
  empty : g.requires = []
  alloc : r.parent.effects.contains .Alloc = true
  thread : r.parent.effects.contains .Thread = true
  raw : ∃ decl, r.parent.locals[13]? = some decl ∧ decl.ghost = false ∧
    decl.ty = EchoShared.atomic
  option : EchoShared.localTypes r.parent [(14,.Option (.Shared EchoShared.atomic))] = true
  makes : EchoShared.maker .AtomicNew (.Int .U64) EchoShared.atomic g = true
  wraps : EchoShared.matchesRecord p 33 EchoShared.atomic (spelling w) .SharedTryNew = true
  fits : Raw.Full.fits p false 64 (.Int .U64) (EchoCounter.word 0) = true
  zero : ∃ sp, (code r x q)[13]? =
    some ⟨.Call (some 13) (.Fn 23) [.Value (.Const (.Int "0" .U64))] [],18,sp⟩
  take : ∃ sp, (code r x q)[14]? =
    some ⟨.Call (some 14) (.Fn 33) [.Value (.Move 13)] [],19,sp⟩

theorem layoutOK (h : Context p req r x q addr cap) (ok : checked p = true) :
    ∃ g w, Layout p r x q g w := by
  have exactBody : Limit.body r x = code r x q := by
    have kind := (Limit.site h.first h.ready h.second).2
    simp only [Limit.body,Header.block,code,h.tail,← kind]
    cases x.header.next
    rfl
  have eq : r.parent.body = some (code r x q) := by
    rw [← exactBody,h.first.parent,h.second.tail];rfl
  simp only [checked,Bool.and_eq_true,Option.isSome_iff_exists,Option.any_eq_true,
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨opt,_,scan⟩,g,maker,empty⟩,w,packer,wraps⟩,fit⟩ := ok
  obtain ⟨_,_,types,decl,_⟩ := sites h opt
  simp only [counterCode,h.first.shape.caller,maker,packer,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq] at scan
  obtain ⟨_,rfl,_,_,_,rfl,_,rfl,_,leaf,_,body,read⟩ := scan
  cases Option.some.inj (body.symm.trans eq)
  split at read <;> try contradiction
  rename_i a zero
  split at read <;> try contradiction
  rename_i b take
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at leaf
  simp only [EchoShared.entryTypes,Bool.and_eq_true] at types
  have locals := types.2
  simp only [EchoShared.localTypes,List.all_cons,List.all_nil,Bool.and_eq_true] at locals
  have raw := locals.2.2.2.2.2.2.1
  simp only [Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at raw
  simp only [EchoShared.declarations,maker,Option.any_some,Bool.and_eq_true] at decl
  refine ⟨g,w,opt,maker,packer,leaf.1.1.1.1,leaf.1.1.1.2,leaf.1.1.2,empty,
    types.1.1.1.1.2,types.1.1.1.2,raw,?_,decl.1.1.1.1.1,wraps,fit,⟨a,zero⟩,⟨b,take⟩⟩
  simp only [EchoShared.localTypes,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨locals.2.2.2.2.2.2.2.1,trivial⟩

#print axioms layoutOK
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
