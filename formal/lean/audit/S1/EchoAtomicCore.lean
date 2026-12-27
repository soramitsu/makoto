import AtomicWords
import EchoSharedLoop

/-! Locate the two increments and the shutdown load in the canonical
    Windows service. Check the spawn result conversions and the guard
    consuming the value returned by the load. -/
namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Site where
  | service | failed | poll
  deriving DecidableEq

def slot : Site → Nat | .service => 2 | _ => 17
def dst : Site → Nat | .service => 35 | .failed => 42 | .poll => 46
def increments : Site → Bool | .poll => false | _ => true

def decl (add : Bool) (f : Func) : Bool :=
  f.name.modName == "@builtin" && f.isPublic && !f.test && !f.mayDiverge &&
  !f.inlineAlways && !f.clearRegisters && f.contractCases.isEmpty &&
  f.requires.isEmpty && f.traitContract.isNone && f.decreases.isEmpty &&
  decide (f.effects = [.Thread]) && f.body.isNone && decide (f.ret = .Int .U64) &&
  (match f.ensures with | [⟨⟨.Bool true,.Bool,_⟩,.Intrinsic,_⟩] => true | _ => false) &&
  (match add,f.intrinsic,f.params with
   | true,some (.Sync .AtomicFetchAddWrap),[⟨0,.Ref⟩,⟨1,.Value⟩] =>
     f.name.name == "atomic_fetch_add_wrap<u64>" && f.locals.length == 2 &&
       localTypes f [(0,atomic),(1,.Int .U64)]
   | false,some (.Sync .AtomicLoad),[⟨0,.Ref⟩] =>
     f.name.name == "atomic_load<u64>" && f.locals.length == 1 && localTypes f [(0,atomic)]
   | _,_,_ => false)

def locations (p : Schema.Program) : Option (Site → Stmt) := do
  guard ((p.fns[21]?).any (decl true) && (p.fns[22]?).any (decl false))
  let workerFn ← p.fns[7]?
  let entry ← p.fns[10]?
  guard (localTypes workerFn [(35,.Int .U64)] && localTypes entry
    [(22,.Int .U64),(42,.Int .U64),(46,.Int .U64),(47,.Bool)])
  let service ← workerFn.body
  let x ← service[6]?
  let code ← entry.body
  let loop ← code[21]?
  let .While [] (.Const (.Bool true)) [] [] body _ := loop.kind | none
  let [⟨.Switch (.Move 35)
      [⟨.Bind 1 [some 36],[⟨.Let 37 (.Variant 4 0 [.Move 36]),56,_⟩]⟩,
       ⟨.None,[⟨.Let 38 (.Struct 3 []),57,_⟩,⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,_⟩]⟩],55,_⟩,
       ⟨.Switch (.Move 37)
      [⟨.Bind 0 [some 39],[⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,_⟩]⟩,
       ⟨.Bind 1 [none],[⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,_⟩,
         ⟨.Let 41 (.Use (.Copy 40)),62,_⟩,y,⟨.Let 43 (.Use (.Copy 42)),64,_⟩]⟩],59,_⟩] :=
    body.drop 15 | none
  let wait ← code[24]?
  let .While [] (.Const (.Bool true)) [] []
      [z,⟨.Let 47 (.Binary .Ge (.Copy 46) (.Copy 22)),69,_⟩,
       ⟨.If (.Copy 47) [⟨.Break 0,71,_⟩] [],70,_⟩,
       ⟨.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,_⟩,
       ⟨.Let 49 (.Use (.Copy 48)),73,_⟩] _ := wait.kind | none
  return fun | .service => x | .failed => y | .poll => z

def recognize : Stmt → Option Site
  | ⟨.Call (some 35) (.Fn 21) [.Shared ⟨2,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],52,_⟩ =>
    some .service
  | ⟨.Call (some 42) (.Fn 21) [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],63,_⟩ =>
    some .failed
  | ⟨.Call (some 46) (.Fn 22) [.Shared ⟨17,[.Deref]⟩] [],68,_⟩ => some .poll
  | _ => none

def accepts (p : Schema.Program) : Bool :=
  safe p && (locations p).any fun f =>
    [Site.service,.failed,.poll].all fun a => decide (recognize (f a) = some a)

def verify (bs : List UInt8) : Bool := (EchoLock.decode bs).any accepts

def refs (a : Site) (m h : Handle) : Slots :=
  if a = .service then worker m h else parent m h

def resolve (s : Slots) (tag : Nat) (stmt : Stmt) : Option (Site × Nat) := do
  let a ← recognize stmt
  let some h ← get s (slot a) | none
  let .atomic := h.kind | none
  guard (0 < h.id ∧ h.tag = tag)
  return (a,h.id)

theorem identified {a : Site} {stmt : Stmt} {j : Nat} (read : recognize stmt = some a)
    (m : Handle) (tag : Nat) (pos : 0 < j) :
    resolve (refs a m (counter j tag)) tag stmt = some (a,j) := by
  have found : get (refs a m (counter j tag)) (slot a) = some (some (counter j tag)) := by
    cases a <;> rfl
  simp only [resolve,read,Option.bind_eq_bind,Option.bind_some,found]
  simp [counter,guard,pos]

theorem decoded {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ safe p = true ∧ locations p = some f ∧
      ∀ a, recognize (f a) = some a := by
  simp only [verify,accepts,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨p,read,safeP,f,loc,all⟩ := ok
  rw [EchoLock.decodeExact] at read
  refine ⟨p,f,Raw.uniqueAt read,safeP,loc,fun a => all a ?_⟩
  cases a <;> simp

#print axioms decoded
#print axioms identified
end Makoto.S1.EchoCounter
