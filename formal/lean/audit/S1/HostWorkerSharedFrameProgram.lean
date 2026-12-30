import HostWorkerSharedFrameLoan
import HostWorkerSharedProgram

/-! From a real positive receive to the parser call. The exact lower
    bound concerns the call itself. No parser result is supplied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {z q w : Start} {t : Store} {sp : Span}
    {body : EchoStart.Body} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {code : Raw.Block}

variable {bs : List UInt8}

def frameChecked (p : Schema.Program) : Bool :=
  p.fns[20]?.any (EchoFrameInput.check p)

def parse (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Positive.Suspended := do
  let (false,v) ← receive p b q | none
  advance p b v

structure Parsing (p : Schema.Program) (b : Raw.Budget) (x y : Int) (q w : Start)
    (body : EchoStart.Body) (frame : Func) (inner : EchoHandoff.Inner)
    (code : Raw.Block) (t : Store) [Meaning] : Prop where
  received : receive p b q = some (false,opened w body x t)
  read : Read w x y t
  typed : Static.Admissible p frame (EchoFrameInput.args (prefixBytes w x) 4096)
  required : Requires p frame (EchoFrameInput.args (prefixBytes w x) 4096)
  exactBudget : (parse p b q).isSome = true ↔ 27 ≤ b.steps ∧ 2 < b.depth
  result : ∀ r, parse p b q = some r ↔
    27 ≤ b.steps ∧ 2 < b.depth ∧ ParserEntry p b w x y body frame inner code t r

theorem parses [Meaning] (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Prefix p f g decl body b x y z q w)
    (ok : EchoHandoff.verify p = true) (checked : frameChecked p = true)
    (steps : 22 ≤ b.steps) (depth : 1 < b.depth)
    (yes : 0 < (z.data.host.tape 0 (request x)).val.status) :
    ∃ code t, Parsing p b x y q w body frame inner code t := by
  have hit : 0 < (reply w x).status := by rw [h.requested]; exact yes
  obtain ⟨t,run⟩ := h.ran
  rw [if_pos hit] at run
  obtain ⟨received,read⟩ := run
  obtain ⟨slot,code,fn⟩ := Positive.target point
  rw [frameChecked,slot,Option.any_some] at checked
  have input : Read w x y t := read
  obtain ⟨typed,required⟩ := input.arguments checked
  have eq : parse p b q =
      if 27 ≤ b.steps ∧ 2 < b.depth then some (frameState w x body inner frame code t)
      else none := by
    simp only [parse,received,Option.bind_eq_bind,Option.bind_some]
    exact frameStep point h.transferred.carried ok fn input steps depth
  refine ⟨code,t,received,input,typed,required,?_,?_⟩
  · rw [eq]
    split
    · rename_i enough
      exact ⟨fun _ => enough,fun _ => rfl⟩
    rename_i short
    exact ⟨by intro h; contradiction,fun h => (short h).elim⟩
  intro r
  rw [eq]
  split
  · rename_i enough
    constructor
    · intro same
      cases Option.some.inj same
      exact ⟨enough.1,enough.2,layout point h.transferred.carried fn input enough.2⟩
    rintro ⟨_,_,entry⟩
    rw [entry.exactly]
  rename_i short
  exact ⟨by intro h; contradiction,fun h => (short ⟨h.1,h.2.1⟩).elim⟩

theorem handoff (ok : inspect bs = some p) : EchoHandoff.verify p = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,⟨⟨_,checked⟩,_⟩,rfl⟩ := ok
  exact checked

theorem parserFromBytes [Meaning] (ok : inspect bs = some p) (checked : frameChecked p = true)
    (steps : 22 ≤ b.steps) (depth : 1 < b.depth) (z : Start)
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1)
    (yes : 0 < (z.data.host.tape 0 (request x)).val.status) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body q w frame inner code t, Prefix p f g decl body b x y z q w ∧
      Parsing p b x y q w body frame inner code t := by
  obtain ⟨unique,f,decl,g,frame,_,body,_,_,inner,_,_,entry,point,closed,accepted⟩ := inspected ok
  obtain ⟨q,w,path⟩ := first entry point closed accepted pos signed waiter z steps depth
  obtain ⟨code,t,result⟩ := parses point path (handoff ok) checked steps depth yes
  exact ⟨unique,f,decl,g,body,q,w,frame,inner,code,t,path,result⟩

#print axioms parses
#print axioms handoff
#print axioms parserFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
