import HostProjectedCalleeRun

/-! Apply the stack rule to the three forms of index evidence,
    then instantiate the existing source postcondition theorem for the
    actual returned value and both scheduled executions. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

open Cooperative.Network.Typed.Clock
variable {bytes : List UInt8} {code : Block} {paths : List Post.Path}

def startFacts (f : Func) : Lengths.Both × Stack :=
  ((Ranges.initial f,Lengths.guards f),⟨Post.initial f,[]⟩)

def emit (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat × List Post.Path) := do
  let (p,f,code,r) ← Controls.measure bytes fid ids depth n
  let c ← Raw.beginAt machine p fid
  let paths ← generate Lengths.paired p f n c none (startFacts f)
  return (p,f,code,r,paths)

theorem emitted (made : emit bytes fid ids depth n = some (p,f,code,r,paths)) :
    Controls.measure bytes fid ids depth n = some (p,f,code,r) ∧
    Raw.decodeAll bytes = some p ∧ p.fns[fid]? = some f ∧ f.body = some code ∧
    ∃ c, Raw.beginAt machine p fid = some c ∧
      generate Lengths.paired p f n c none (startFacts f) = some paths := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,measured,c,first,_,scan,rfl,rfl,rfl,rfl,rfl⟩ := made
  refine ⟨measured,?_,?_,?_,c,first,scan⟩ <;>
    simp only [Controls.measure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at measured <;>
    obtain ⟨_,read,_,_,_,idx,_,body,_,_,_,_,rfl,rfl,rfl,rfl⟩ := measured <;> assumption

theorem correct [Goal.Meaning]
    (made : emit bytes fid ids depth n = some (p,f,code,r,paths))
    (all : Post.AllGoals p f paths) : Post.Correct bytes p f fid r := by
  rintro obs a rfl ⟨s,typed⟩ pre enough
  obtain ⟨cost,read,idx,_,_,first,scan⟩ := emitted made
  obtain ⟨verified,atEntry,price⟩ := measured cost typed
  rw [atEntry] at first
  cases first
  have room : Room a.budget a.fuel (Flow.initialAt a code) r :=
    ⟨enough.1,by simpa [Flow.initialAt,Flow.cursor] using enough.2.1,
      by simpa [Flow.initialAt,Flow.cursor] using enough.2.2⟩
  obtain ⟨ready,aligned⟩ := CallsFlow.opened verified
    (Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2)
  have known : Known Lengths.paired a.args (start a f s).host.calls (startFacts f) := by
    have prepared := (StaticVec.unpack typed).1
    exact ⟨⟨Ranges.entryValid prepared pre,Lengths.entryValid prepared pre⟩,
      Post.beginAt prepared,by simp [startFacts,History]⟩
  have table := (CallsFlow.verified verified).2.2.2.2.1
  obtain ⟨out,success,bound,has,describes⟩ := run Lengths.paired pre table ready
    (by simp [HostBox.start,HostBox.initial]) known price room (fun _ eq => nomatch eq) scan
  have done := aligned.trans success
  refine ⟨out,done,bound,has,?_,Projection.scheduled (Raw.uniqueAt read) idx done⟩
  rcases describes with nil|⟨path,mem,hit⟩
  · intro cl inside
    simp [nil] at inside
  exact Post.promises all mem hit

#print axioms emitted
#print axioms correct
end Makoto.S1.HostReserve.Projected.Callee
