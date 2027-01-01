import HostProjectedAllPostsSource

/-! Scan the original function table including every declaration with
    a body and a postcondition. Require the contract to occur at the
    start of the actual obligations before using its generated guards. -/
namespace Makoto.S1.HostReserve.Projected.AllPosts
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network

def covers (p : Schema.Program) (ids : List Nat) (i : Nat) (f : Func) :=
  decide (i ∉ ids) && Ensure.supported f.ret &&
    ((f.requires.all (fun c => Refinements.ordinary c.prop) &&
      (OptionCases.questions p i f).isSome) ||
    (Refinements.body p ids i f && Fields.clauses p f))

def scan (p : Schema.Program) (ids : List Nat) :=
  p.fns.zipIdx.all fun (f,i) =>
    !f.body.isSome || f.ensures.isEmpty || covers p ids i f

def verify (bytes : List UInt8) := do
  let result ← windows bytes
  guard (scan result.1 result.2.2.1)
  return result

theorem checked : verify bytes = some (p,t,ids,fid,table) ↔
    windows bytes = some (p,t,ids,fid,table) ∧ scan p ids = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,ok,_,yes,rfl⟩
    exact ⟨ok,yes⟩
  exact fun ⟨ok,yes⟩ => ⟨_,ok,(),yes,rfl⟩

def Judgment (bytes : List UInt8) (p : Schema.Program) (t : Packet)
    (ids : List Nat) (fid : Nat) (table : Table) :=
  Established bytes p t ids fid table ∧ scan p ids = true

theorem judgment (ok : verify bytes = some (p,t,ids,fid,table)) :
    Judgment bytes p t ids fid table :=
  ⟨established (checked.mp ok).1,(checked.mp ok).2⟩

theorem reached (all : scan p ids = true) (idx : p.fns[i]? = some f)
    (body : f.body.isSome = true) (post : f.ensures ≠ []) :
    i ∉ ids ∧ Ensure.supported f.ret = true ∧
      ((f.requires.all (fun c => Refinements.ordinary c.prop) = true ∧
        ∃ out, OptionCases.questions p i f = some out) ∨
      (Refinements.body p ids i f = true ∧ Fields.clauses p f = true)) := by
  have here := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  have yes : covers p ids i f = true := by simpa [body,post] using here
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at yes
  exact ⟨yes.1.1,yes.1.2,yes.2⟩

theorem prefixRows {row : List Goal.Obligation} (read : EchoProgram.picked p f = some row)
    (claims : Public p t (Discharged.publicBody (i,row)))
    (ok : OptionCases.questions p i f = some gs) :
    OptionCases.emit p f = some gs ∧ Goal.contract p f = some gs ∧
    (Discharged.publicBody (i,row)).take gs.length = gs ∧ Public p t gs := by
  simp only [OptionCases.questions,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,questions,made,actual,pick,_,eq,rfl⟩ := ok
  cases pick.symm.trans read
  have span : (Discharged.publicBody (i,row)).take questions.length = questions := by
    have back := congrArg (List.map fun k :
        Option Nat × Goal.Class × List Goal.Var × List Goal.Term × Goal.Term =>
      Goal.Obligation.mk k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2) eq
    simpa [List.map_map,Function.comp_def,Duty.stamp] using back
  have kept : ∀ g ∈ questions, g ∈ Discharged.publicBody (i,row) := by
    intro g mem
    have sub : g ∈ (Discharged.publicBody (i,row)).take questions.length := by rwa [span]
    exact List.mem_of_mem_take sub
  exact ⟨made,OptionCases.declaration made,span,
    fun g mem => claims.1 g (kept g mem),
    fun m law g mem => claims.2 m law g (kept g mem)⟩

#print axioms checked
#print axioms judgment
#print axioms reached
#print axioms prefixRows
end Makoto.S1.HostReserve.Projected.AllPosts
