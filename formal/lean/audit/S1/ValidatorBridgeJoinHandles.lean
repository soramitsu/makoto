import ValidatorBridgeJoinService
import ThreadQuestions

/-! Compare ordered initialization flags with the handle lifetimes
    of the service, listener and forwarding closure. A missing flag,
    an uncertain handle or a hole rejects the observation. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
open Schema Raw Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Keys := List (Option (List Nat))

def held (x : Flow.Init) (i : Nat) : Option Bool := do
  let whole ← x.whole[i]?
  let possible ← x.maybe[i]?
  guard (whole = possible && !x.holes.any (fun h => h.1.localId == i))
  return whole

def observed (ids : List Nat) : Option Flow.Init → Option (Option (List Nat))
  | none => some none
  | some x => do
    let occupied ← ids.filterM (held x)
    return some occupied

def workerKeys : Keys := List.replicate 11 (some [1,2]) ++ [some [1],some [],none]
def parentKeys : Keys := List.replicate 10 (some []) ++
    [some [8],some [9],some [10],some [12],some [12,13],some [12,14],some [12,15]] ++
    List.replicate 9 (some [12,17]) ++ [some [12],some [],none]
def childKeys : Keys := [some [1,2],some [],none]
def resources := [8,9,10,11,12,13,14,15,16,17,31,32,33,34,35,36,37,39]

def sample (p : Schema.Program) (n slot : Nat) (ids : List Nat) (keys : Keys) : Option Rows := do
  let f ← p.fns[slot]?
  guard (Calls.framed f)
  let body ← f.body
  let rows ← scan p f n body
  guard (rows.mapM (observed ids) = some keys)
  return rows

structure Report where
  worker : Rows
  parent : Rows
  child : Rows

def support (p : Schema.Program) : Bool :=
  EchoClose.accepts p && EchoClosure.check p && EchoDetach.check p &&
    (p.fns[35]?).any (fun g => g.body.isNone && ThreadQuestions.signature g (.Sync .TaskCurrent)) &&
    (p.fns[37]?).any (fun g => g.body.isNone && ThreadQuestions.signature g (.Sync .TaskPark))

def check (p : Schema.Program) (n : Nat) : Option Report := do
  guard (support p && selection p slots n)
  let worker ← sample p n 7 [1,2] workerKeys
  let parent ← sample p n 10 resources parentKeys
  let child ← sample p n 14 [1,2] childKeys
  return ⟨worker,parent,child⟩

def verify (bs : List UInt8) (n : Nat) : Option (Schema.Program × Report) := do
  let p ← Goal.Subset.readCore bs
  return (p,← check p n)

variable {p : Schema.Program} {x : Flow.Init} {i n : Nat} {ids : List Nat}
    {keys : Keys} {r : Rows} {result : Report} {bs : List UInt8}

theorem agreed {v : Bool} (ok : held x i = some v) :
    x.whole[i]? = some v ∧ x.maybe[i]? = some v ∧
      ∀ e ∈ x.holes, e.1.localId ≠ i := by
  simp only [held,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,beq_iff_eq,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,one,b,two,_,⟨eq,no⟩,rfl⟩ := ok
  subst b
  exact ⟨one,two,no⟩

def Measured (p : Schema.Program) (n i : Nat) (ids : List Nat) (keys : Keys) (rows : Rows) : Prop :=
  rows.mapM (observed ids) = some keys ∧
  ∃ f body, p.fns[i]? = some f ∧ f.body = some body ∧
    (∀ flag : Bool, scanWith (via p f flag) n body (Static.begin f) = some ⟨none,[]⟩) ∧
    rows.length = body.length + 1

theorem sampled (ok : sample p n i ids keys = some r) : Measured p n i ids keys r := by
  simp only [sample,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,idx,_,_,body,decl,_,run,_,obs,rfl⟩ := ok
  exact ⟨obs,f,body,idx,decl,complete run⟩

structure Checked (p : Schema.Program) (n : Nat) (r : Report) : Prop where
  closed : StaticFlow.selection p slots = true
  service : EchoClose.accepts p = true
  handoff : EchoClosure.check p = true
  detach : EchoDetach.check p = true
  worker : Measured p n 7 [1,2] workerKeys r.worker
  parent : Measured p n 10 resources parentKeys r.parent
  child : Measured p n 14 [1,2] childKeys r.child

theorem checked (ok : check p n = some result) : Checked p n result := by
  simp only [check,support,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨service,relay⟩,detach⟩,_⟩,_⟩,calls⟩,_,a,_,b,_,c,rfl⟩ := ok
  exact ⟨selected calls,service,relay,detach,sampled a,sampled b,sampled c⟩

theorem original (ok : verify bs n = some (p,result)) :
    (∀ q, Represents bs q ↔ q = p) ∧ Checked p n result ∧
    ∃ f sp code a, EchoClose.Bundle p f sp code a := by
  simp only [verify,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,found,rfl,rfl⟩ := ok
  have proof := checked found
  refine ⟨uniqueAt read,proof,?_⟩
  have done : EchoClose.verify bs = true := by
    simp only [EchoClose.verify,EchoLock.decodeExact,read,Option.any_some,proof.service]
  obtain ⟨q,f,sp,body,a,_,uniq,bundle⟩ := EchoClose.checked done
  have same := (uniqueAt read q).mp ((uniq q).mpr rfl)
  subst q
  exact ⟨_,_,_,_,bundle⟩

#print axioms agreed
#print axioms sampled
#print axioms checked
#print axioms original
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
