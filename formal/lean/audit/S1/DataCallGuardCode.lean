import DataCallGuardPreserve

/-! A static derivation of the admissible instruction sequences.
    Plain entries carry no path fact. Only the unequal arm immediately
    after a recognized test gains one extra fact. Read-only local
    computations and immediate calls can carry it forward when they
    preserve both indices. All suspended continuations are plain. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Stage where
  | plain
  | test (i j h : Nat) (positive : Bool)
  | unequal (i j : Nat)

def Active (m : Store) : Stage → Prop
  | .plain => True
  | .test i j h pos => Test m i j h pos
  | .unequal i j => Distinct m i j

def children : StmtKind → List Block
  | .If _ a b => [a,b]
  | .While a _ _ _ b _ => [a,b]
  | .Switch _ arms => arms.map (·.body)
  | _ => []

def Covers (p : Program) (sites : List Site) (fid : Nat) (extra : List Term) (x : Stmt) : Prop :=
  ∀ dst i xs ghosts f g, x.kind = .Call dst (.Fn i) xs ghosts →
    p.fns[fid]? = some f → p.fns[i]? = some g →
    (duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true) →
      ∃ a ∈ sites, a.caller = fid ∧ a.site = x.site ∧ a.target = i ∧ a.args = xs ∧
        a.sym.facts = typeFacts p f ++ extra

def reads : Operand → Bool
  | .Copy _ | .Const _ => true
  | _ => false

def unchanged : Rvalue → Bool
  | .Use a | .Coerce a | .Unary _ a => reads a
  | .Binary _ a b => reads a && reads b
  | .Len _ | .Load _ => true
  | _ => false

inductive Code (p : Program) (sites : List Site) (fid : Nat) : Stage → Block → Prop where
  | nil : Code p sites fid .plain []
  | ordinary {x : Stmt} {rest : Block}
      (covered : Covers p sites fid [] x)
      (below : ∀ block ∈ children x.kind, Code p sites fid .plain block)
      (later : Code p sites fid .plain rest) :
      Code p sites fid .plain (x :: rest)
  | letCompare {positive : Bool} {h i j site : Nat} {span : Span} {rest : Block}
      (left : i ≠ h) (right : j ≠ h)
      (later : Code p sites fid (.test i j h positive) rest) :
      Code p sites fid .plain (⟨compare h i j positive,site,span⟩ :: rest)
  | split {positive : Bool} {h i j site : Nat} {span : Span} {yes no rest : Block}
      (pass : Code p sites fid (.unequal i j) (if positive then yes else no))
      (fail : Code p sites fid .plain (if positive then no else yes))
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.test i j h positive) (⟨.If (.Copy h) yes no,site,span⟩ :: rest)
  | keep {i j h site : Nat} {span : Span} {rest : Block} {r : Rvalue}
      (left : i ≠ h) (right : j ≠ h) (stable : unchanged r = true)
      (later : Code p sites fid (.unequal i j) rest) :
      Code p sites fid (.unequal i j) (⟨.Let h r,site,span⟩ :: rest)
  | guarded {i j k site : Nat} {span : Span} {rest : Block} {xs : List Arg}
      {dst : Option Nat} {ghosts : List Spec}
      (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
      (covered : Covers p sites fid [claim i j] ⟨.Call dst (.Fn k) xs ghosts,site,span⟩)
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.unequal i j) (⟨.Call dst (.Fn k) xs ghosts,site,span⟩ :: rest)
  | carry {i j k site : Nat} {span : Span} {rest : Block} {xs : List Arg}
      {dst : Option Nat} {ghosts : List Spec}
      (stable : keeps p i j dst k xs = true)
      (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
      (covered : Covers p sites fid [claim i j] ⟨.Call dst (.Fn k) xs ghosts,site,span⟩)
      (later : Code p sites fid (.unequal i j) rest) :
      Code p sites fid (.unequal i j) (⟨.Call dst (.Fn k) xs ghosts,site,span⟩ :: rest)

variable {p : Program} {sites : List Site} {fid : Nat} {u : Stage} {s : Store}
  {k : Spine Window} {w next : Window} {x : Stmt} {c : Config Window}

def All (p : Program) (sites : List Site) : Prop :=
  ∀ fid f body, p.fns[fid]? = some f → f.body = some body → Code p sites fid .plain body

def Plain (p : Program) (sites : List Site) (fid : Nat) : Cont Window → Prop
  | .block w => Code p sites fid .plain (machine.rest w)
  | .loop l _ _ => Code p sites fid .plain l.head ∧ Code p sites fid .plain l.body

def Stack (p : Program) (sites : List Site) (fid : Nat) (k : Spine Window) : Prop :=
  ∀ y ∈ k, Plain p sites fid y

def Saved (p : Program) (sites : List Site) (c : Config Window) : Prop :=
  ∀ fr ∈ c.saved, Stack p sites fr.fid fr.stack

def Current (p : Program) (sites : List Site) (fid : Nat) (s : Store) : Spine Window → Prop
  | .block w::k => (∃ u, Code p sites fid u (machine.rest w) ∧ Active s u) ∧ Stack p sites fid k
  | k => Stack p sites fid k

def InvAt (p : Program) (sites : List Site) (c : Config Window) (s : Store) : Prop :=
  Current p sites c.live.fid s c.live.stack ∧ Saved p sites c

theorem cons {y : Cont Window} :
    Stack p sites fid (y::k) ↔ Plain p sites fid y ∧ Stack p sites fid k := by simp [Stack]

theorem safe (prior : Stack p sites fid k) : Current p sites fid s k := by
  cases k with
  | nil => exact prior
  | cons y k =>
    cases y with
    | loop => exact prior
    | block => exact ⟨⟨.plain,(cons.mp prior).1,trivial⟩,(cons.mp prior).2⟩

theorem opened {code : Block} {lock : Bool} (ok : Code p sites fid .plain code) :
    Stack p sites fid (start machine fid code lock).stack := by
  apply cons.mpr
  refine ⟨?_,by simp [Stack]⟩
  change Code p sites fid .plain (machine.rest (machine.start code))
  simpa [machine] using ok

theorem jump {out : Spine Window} {leave : Bool} {d : Nat}
    (prior : Stack p sites fid k) (move : unwind leave d k = .ok out) :
    Stack p sites fid out := by
  obtain ⟨before,l,q,first,after,rfl,_,_,rfl⟩ := target move
  have tail : Stack p sites fid (.loop l q first :: after) := fun _ mem => prior _ (List.mem_append_right _ mem)
  obtain ⟨seen,rest⟩ := cons.mp tail
  split
  · exact rest
  · exact cons.mpr ⟨seen,rest⟩

theorem fetched (found : machine.fetch w = some (x,next)) :
    machine.rest w = x :: machine.rest next := by
  have view := machine.current w
  rw [found] at view
  cases hh : machine.rest w <;> simp_all [uncons]

#print axioms opened
#print axioms jump
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
