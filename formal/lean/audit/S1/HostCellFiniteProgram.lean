import HostCellFinitePool

/-! One canonical program and an admitted finite-limit input. Recover
    the first shared allocation at its actual tick, then reach the
    task identity instruction on the nonzero branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def begin (p : Schema.Program) (r := count) : Option (Func × Chain × Start) := do
  guard (EchoParent.verify p && declaration p)
  let f ← p.fns[10]?
  let first ← entry p f r
  let s ← setup p first
  let q ← runPathAt budget p f [25,26] (s.success grant)
  guard (observe q)
  return (f,s,q)

def inspect (bs : List UInt8) : Option (Schema.Program × Func × Chain × Start) := do
  let p ← EchoLock.decode bs
  return (p,← begin p)

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {q : Start}

theorem program (ok : begin p = some (f,s,q)) :
    First p f s.first.before ∧ Setup p s ∧
    (∀ o, RouteAt budget p f o [25,26] (s.success grant) q) ∧ Current p f q := by
  simp only [begin,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨verified,_⟩,_,fn,_,first,_,set,_,path,_,tested,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,_,_,_,point⟩ := EchoParent.verified verified
  obtain ⟨initial,setup⟩ := prepared (entered fn first) set
  have route := tracedAt setup.frame setup.separate path
  obtain ⟨_,sep,frame,_⟩ := (route grant).result
  exact ⟨initial,setup,route,observed fn (frame.trans setup.frame) sep point.task point.entry tested⟩

theorem fromBytes (ok : inspect bs = some (p,f,s,q)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧ First p f s.first.before ∧ Setup p s ∧
    (∀ o, RouteAt budget p f o [25,26] (s.success grant) q) ∧ Current p f q := by
  simp only [inspect,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,read,_,_,_,start,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,program start⟩

#print axioms program
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
