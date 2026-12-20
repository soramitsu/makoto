import MultiCall
import MultiDecode

/-! Execute the actual decoded copy assignments and unit return. Replaying
a projected call uses the two loan paths and the callee ID read from the
Core statement, with the index operands supplied by the enclosing code. -/
namespace Makoto.S1.Multi

private def runBody (id : Nat) : List Schema.Stmt → Frame → Option Frame
  | [⟨.Return none,_,_⟩],s => some s
  | ⟨.Assign dst (.Copy src),site,_⟩ :: rest,s => do
    let t ← (execute ⟨id,site⟩ s (.assign (Mixed.place dst) (.copy src))).toOption
    runBody id rest t
  | _,_ => none

def runAt (p : Schema.Program) (id : Nat) (s : Frame) : Option Frame := do
  runBody id (← (p.fns[id]?).bind (·.body)) s

abbrev runPut (p : Schema.Program) := runAt p 5

variable {p : Schema.Program} {q : Shape} {rev : Bool} {site dst : Nat}

theorem run_put (h : interpret p = some q) (s : Frame) :
    runPut p s = (put s).toOption := by
  obtain ⟨a,b,c,body⟩ := put_body h
  unfold runPut runAt
  rw [body]
  change ((execute ⟨5,0⟩ s (.assign ⟨0,[]⟩ (.copy 1))).toOption.bind fun t =>
    (execute ⟨5,1⟩ t (.assign ⟨1,[]⟩ (.copy 2))).toOption.bind some) = _
  unfold put
  cases execute ⟨5,0⟩ s (.assign ⟨0,[]⟩ (.copy 1)) <;> simp <;> rfl

def runSite (p : Schema.Program) (stmt : Schema.Stmt) (fixed : Option Nat)
    (site src : Nat) (s : Frame) : Option Frame := do
  let plan ← Mixed.atCall p stmt
  let [⟨_,⟨a,[.index i]⟩,true,false⟩,⟨_,⟨b,[.index j]⟩,true,false⟩] := plan.loans | none
  let t ← (execute ⟨6,site⟩ s (.bounds i (firstIndex fixed src) ⟨a,[]⟩)).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bounds j (.copy src) ⟨b,[]⟩)).toOption
  let (saved,input) ← Mixed.prepare u plan
  let out ← runAt p plan.id input
  Mixed.finish plan saved out .unit

theorem run_site_of {stmt : Schema.Stmt} (h : interpret p = some q)
    (plan : Mixed.atCall p stmt = some (putPlan rev dst)) (fixed : Option Nat)
    (src : Nat) (s : Frame) : runSite p stmt fixed site src s = step rev fixed site src dst s := by
  have same : runAt p 5 = fun t => (put t).toOption := funext (run_put h)
  simp [runSite,step,plan,putPlan,same]

theorem run_site (h : interpret p = some q) (link : Connected p q)
    (mem : (site+2,putPlan rev dst) ∈ q.calls) :
    ∃ stmt ∈ callSites p, stmt.site = site+2 ∧
      ∀ fixed src s, runSite p stmt fixed site src s = step rev fixed site src dst s := by
  obtain ⟨stmt,found,loc,plan⟩ := link.site mem
  refine ⟨stmt,found,loc,?_⟩
  intro fixed src s
  exact run_site_of h plan fixed src s

end Makoto.S1.Multi
