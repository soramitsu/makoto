import WindowsInvocationExit
import WindowsInvocationTerms

/-! Recover the return instruction immediately before the final
    program counter. Read each original clause only after running
    both typed continuations. False clauses still produce goals. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Out := Raw.Full.Answer Raw.Window Calls.State Raw.Full.Value

def siteOf (entry : Nat) (s : Raw.Config Raw.Window) : Option Nat := do
  guard (s.live.fid = entry ∧ s.saved = [])
  let .block ⟨body,k+1⟩ :: _ := s.live.stack | none
  let some ⟨.Return _,site,_⟩ := body[k]? | none
  return site

def questions (p : Schema.Program) (entry : Nat) (f : Func)
    (args : List Raw.Full.Value) (out : Out) : Option (List Goal.Obligation) := do
  let site ← siteOf entry out.state
  emit p f args out.memory.live.store out.value site

def continuations (b : Raw.Budget) (args : List Raw.Full.Value) (input : Calls.Oracle)
    (deniedFuel : Nat) (run : Option (Schema.Program × Nat × Func × JoinResults)) :
    Option (Schema.Program × Nat × JoinResults × Denial) := do
  let (p,i,_,r) ← run
  let f ← p.fns[i]?
  let cfg ← Raw.beginAt Raw.machine p i
  let store ← Calls.prepare p f args
  let no ← Declined.check Raw.machine p b (solo 0 cfg) (Calls.boot f i store b input)
    false 0 deniedFuel
  return (p,i,r,no)

def execute (bs : List UInt8) (depth : Nat) (b : Raw.Budget) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (sizes : Sizes) (deniedFuel : Nat) :
    Option (Schema.Program × Nat × JoinResults × Denial) := do
  continuations b args input deniedFuel (executeYield bs depth b args input sizes)

variable {bs : List UInt8} {depth entry deniedFuel : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {r : JoinResults}
    {no : Denial}

theorem evaluated (ok : execute bs depth b args input sizes deniedFuel = some (p,entry,r,no)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some no.caller ∧
    (Post.clauses p no.caller args r.parent.memory.live.store r.parent.value = true →
     Post.clauses p no.caller args no.out.memory.live.store no.out.value = true →
     verifyRecovery bs depth b args input sizes deniedFuel = some (p,entry,r,no)) := by
  simp only [execute,continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨p,i,g,r,ran,f,fn,cfg,init,store,prep,no,bad,rfl,rfl,rfl,rfl⟩ := ok
  have full := ran
  simp only [executeYield,yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at full
  obtain ⟨p,dec,i,root,_,_,_,_,g,atFn,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    r,_,_,_,rfl,rfl,rfl,rfl⟩ := full
  obtain ⟨current,_,_⟩ := Declined.verified bad
  change p.fns[i]? = some no.caller at current
  cases Option.some.inj (fn.symm.trans current)
  cases Option.some.inj (atFn.symm.trans current)
  refine ⟨Raw.uniqueAt dec,root,current,?_⟩
  intro yes denied
  simp only [verifyRecovery,verifyYield,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    ran,yes,current,init,prep,bad,denied,guard,if_true]

#print axioms evaluated
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
