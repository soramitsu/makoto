import HostHeapEarlyPaths
import HostHeapForkCheck

/-! Scan a branch with the remainder of its enclosing block on a
    continuation stack. If an arm finishes normally the scan continues
    with that suffix at the actual output state of the arm. A return
    ends the scan without processing any pending blocks. -/
namespace Makoto.S1.HostReserve.StaticBox.Early
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev Visit := Func → Static.St → Block → List Block → Option Cost

def Sound (p : Schema.Program) (visit : Visit) :=
  ∀ {f st code tail a}, visit f st code tail = some a →
    Reaches p f st code tail a ∧ a.draws ≤ a.ticks

def body (p : Schema.Program) (visit : Visit) (f : Func) : Option Cost := do
  guard (Calls.declared p f = true)
  visit f (Static.begin f) (← f.body) []

def direct (p : Schema.Program) (visit : Visit) (f : Func) (st : Static.St) :
    StmtKind → Option (Static.St × Cost)
  | .Call dst (.Fn i) args ghosts => do
    let g ← p.fns[i]?
    guard (g.intrinsic.isNone && Calls.gentle f (.Call dst (.Fn i) args ghosts))
    let u ← Calls.callee StaticFlow.borrow p f st dst i args ghosts
    let child ← body p visit g
    return (u,child.nested)
  | _ => none

def simple (p : Schema.Program) (visit : Visit) (f : Func) (st : Static.St)
    (op : StmtKind) : Option (Static.St × Cost) :=
  match Fork.edge p (fun _ _ _ => none) f st op with
  | some value => some value
  | none => direct p visit f st op

/-- The switch checker uses the entry facts only to identify an arm.
    Each cost includes all further execution up to a return. -/
def pending (visit : Visit) (tail : List Block) : Across.Scan :=
  fun f st code => (visit f st code tail).map fun a => (st,a)

def step (p : Schema.Program) (visit : Visit) (f : Func) (st : Static.St)
    (tail : List Block) : Block → Option Cost
  | [] => match tail with
    | [] => none
    | x::xs => visit f st x xs
  | ⟨.Return arg,_,_⟩::xs => do
    guard (xs.isEmpty && Across.exit p f st (.Return arg))
    return ⟨0,0,0⟩
  | ⟨.If cond yes no,_,_⟩::xs => do
    guard (Calls.gentle f (.If cond yes no) = true)
    let (.Bool,mid) ← Static.operand p f st cond | none
    let a ← visit f mid yes (xs::tail)
    let h ← visit f mid no (xs::tail)
    return Fork.bounds a h
  | ⟨.Switch op arms,_,_⟩::xs =>
    (Fork.switched p (pending visit (xs::tail)) f st op arms).map (·.2)
  | ⟨op,_,_⟩::xs => do
    let (u,a) ← simple p visit f st op
    let h ← visit f u xs tail
    return a.thenDo h

def scan (p : Schema.Program) : Nat → Visit
  | 0 => fun _ _ _ _ => none
  | n+1 => fun f st code tail => step p (scan p n) f st tail code

def measure (p : Schema.Program) (f : Func) (n : Nat) : Option Across.Bound :=
  (body p (scan p n) f).map Across.total

variable {p : Schema.Program} {f : Func} {st u : Static.St} {a : Cost} {visit : Visit}
    {site : Nat} {loc : Span} {op : StmtKind}

theorem prepared (sub : Sound p visit) (ok : body p visit f = some a) : Ready p f a := by
  simp only [body,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,decl,code,found,path⟩ := ok
  exact ⟨decl,(sub path).2,code,found,(sub path).1⟩

theorem simpleStep (sub : Sound p visit) (ok : simple p visit f st op = some (u,a)) :
    Fork.Runs p f st [⟨op,site,loc⟩] u a ∧ a.draws ≤ a.ticks := by
  unfold simple at ok
  split at ok
  · rename_i value found
    cases ok
    exact Fork.checkedEdge (visit := fun _ _ _ => none) (by unfold Fork.Sound; intros; contradiction) found
  unfold direct at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Bool.and_eq_true,Option.isNone_iff_eq_none,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨g,fn,_,⟨plain,quiet⟩,_,callee,child,checked,rfl,rfl⟩ := ok
  obtain ⟨decl,size,code,source,route⟩ := prepared sub checked
  exact ⟨Fork.invokeRoute fn source plain decl quiet callee route,by simp only [Cost.nested];omega⟩

#print axioms prepared
#print axioms simpleStep

end Makoto.S1.HostReserve.StaticBox.Early
