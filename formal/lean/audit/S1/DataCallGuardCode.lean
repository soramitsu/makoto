import DataCallGuardPreserve

/-! A static derivation of the admissible instruction sequences.
    Plain entries carry no path fact. Only the unequal arm immediately
    after a recognized test gains one extra fact. Read-only local
    computations and calls can carry it forward when they preserve both
    indices. Each saved continuation gets a proof for its first return. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Stage where
  | plain
  | test (i j h : Nat) (positive : Bool)
  | unequal (i j : Nat) (cross : Bool)

def Active (m : Store) : Stage → Prop
  | .plain => True
  | .test i j h pos => Test m i j h pos
  | .unequal i j _ => Distinct m i j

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

/-- Caller slots that cannot change on a successful return. A function
    with a body needs the return proof, unlike an immediate operation. -/
def protects (p : Program) (i j : Nat) (dst : Option Nat) (k : Nat) (xs : List Arg) : Bool :=
  let changes := dst.toList ++ xs.flatMap claimed
  (p.fns[k]?).isSome && decide (i ∉ changes ∧ j ∉ changes)

/-- The unchosen switch patterns count too. The guard must survive
    any binding that the machine could install in the selected arm. -/
def transfers (i j : Nat) (kind : StmtKind) : Bool :=
  match kind with
  | .While _ flag _ _ _ _ => reads flag
  | .Switch o _ | .Assign _ o => reads o && decide (i ∉ touched kind ∧ j ∉ touched kind)
  | .Break _ | .Continue _ | .Return _ => true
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
      (pass : Code p sites fid (.unequal i j false) (if positive then yes else no))
      (fail : Code p sites fid .plain (if positive then no else yes))
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.test i j h positive) (⟨.If (.Copy h) yes no,site,span⟩ :: rest)
  | keep {cross : Bool} {i j h site : Nat} {span : Span} {rest : Block} {r : Rvalue}
      (left : i ≠ h) (right : j ≠ h) (stable : unchanged r = true)
      (later : Code p sites fid (.unequal i j cross) rest) :
      Code p sites fid (.unequal i j cross) (⟨.Let h r,site,span⟩ :: rest)
  | guarded {i j k site : Nat} {span : Span} {rest : Block} {xs : List Arg}
      {dst : Option Nat} {ghosts : List Spec}
      (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
      (covered : Covers p sites fid [claim i j] ⟨.Call dst (.Fn k) xs ghosts,site,span⟩)
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.unequal i j false) (⟨.Call dst (.Fn k) xs ghosts,site,span⟩ :: rest)
  | carry {cross : Bool} {i j k site : Nat} {span : Span} {rest : Block} {xs : List Arg}
      {dst : Option Nat} {ghosts : List Spec}
      (stable : protects p i j dst k xs = true)
      (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
      (covered : Covers p sites fid [claim i j] ⟨.Call dst (.Fn k) xs ghosts,site,span⟩)
      (later : Code p sites fid (.unequal i j cross) rest) :
      Code p sites fid (.unequal i j cross) (⟨.Call dst (.Fn k) xs ghosts,site,span⟩ :: rest)

  | crossNil {i j : Nat} : Code p sites fid (.unequal i j true) []
  | fork {cross : Bool} {i j h site : Nat} {span : Span} {yes no rest : Block}
      (left : Code p sites fid (.unequal i j true) yes)
      (right : Code p sites fid (.unequal i j true) no)
      (later : Code p sites fid (.unequal i j cross) rest) :
      Code p sites fid (.unequal i j cross) (⟨.If (.Copy h) yes no,site,span⟩ :: rest)
  | forkLast {i j h site : Nat} {span : Span} {yes no rest : Block}
      (left : Code p sites fid (.unequal i j true) yes)
      (right : Code p sites fid (.unequal i j true) no)
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.unequal i j false) (⟨.If (.Copy h) yes no,site,span⟩ :: rest)

  | control {cross : Bool} {i j : Nat} {x : Stmt} {rest : Block}
      (ok : transfers i j x.kind = true)
      (arms : ∀ arm ∈ children x.kind, Code p sites fid (.unequal i j true) arm)
      (later : Code p sites fid (.unequal i j cross) rest) :
      Code p sites fid (.unequal i j cross) (x :: rest)
  | controlLast {i j : Nat} {x : Stmt} {rest : Block}
      (ok : transfers i j x.kind = true)
      (arms : ∀ arm ∈ children x.kind, Code p sites fid (.unequal i j true) arm)
      (later : Code p sites fid .plain rest) :
      Code p sites fid (.unequal i j false) (x :: rest)

variable {p : Program} {sites : List Site} {fid : Nat} {u : Stage} {s : Store}
  {k : Spine Window} {w next : Window} {x : Stmt} {c : Config Window}

def All (p : Program) (sites : List Site) : Prop :=
  ∀ fid f body, p.fns[fid]? = some f → f.body = some body → Code p sites fid .plain body

def Plain (p : Program) (sites : List Site) (fid : Nat) : Cont Window → Prop
  | .block w => Code p sites fid .plain (machine.rest w)
  | .loop l _ _ => Code p sites fid .plain l.head ∧ Code p sites fid .plain l.body

def Stack (p : Program) (sites : List Site) (fid : Nat) (k : Spine Window) : Prop :=
  ∀ y ∈ k, Plain p sites fid y

/-- Each iteration must retain the original fact across the loop
    head, the condition read and the body. -/
def Cycle (p : Program) (sites : List Site) (fid i j : Nat) (l : Loop) : Prop :=
  reads l.cond = true ∧ Code p sites fid (.unequal i j true) l.head ∧
    Code p sites fid (.unequal i j true) l.body

/-- A block can finish inside a branch, at a protected loop phase or
    at the continuation after the outermost join. -/
inductive Back (p : Program) (sites : List Site) (fid i j : Nat) : Spine Window → Prop where
  | done {k : Spine Window} (plain : Stack p sites fid k) : Back p sites fid i j k
  | join {w : Window} {k : Spine Window}
      (code : Code p sites fid (.unequal i j false) (machine.rest w))
      (plain : Stack p sites fid k) : Back p sites fid i j (.block w :: k)
  | nested {w : Window} {k : Spine Window}
      (code : Code p sites fid (.unequal i j true) (machine.rest w))
      (more : Back p sites fid i j k) : Back p sites fid i j (.block w :: k)

  | repeatLoop {k : Spine Window} {l : Loop} {q : Phase} {first : Bool}
      (loop : Cycle p sites fid i j l) (more : Back p sites fid i j k) :
      Back p sites fid i j (.loop l q first :: k)

def Tail (p : Program) (sites : List Site) (fid : Nat) : Stage → Spine Window → Prop
  | .unequal i j true,k => Back p sites fid i j k
  | _,k => Stack p sites fid k

def Current (p : Program) (sites : List Site) (fid : Nat) (s : Store) : Spine Window → Prop
  | .block w::k => ∃ u, Code p sites fid u (machine.rest w) ∧ Active s u ∧ Tail p sites fid u k
  | .loop l q first::k => Stack p sites fid (.loop l q first::k) ∨
      ∃ i j, Distinct s i j ∧ Cycle p sites fid i j l ∧ Back p sites fid i j k
  | [] => Stack p sites fid []

/-- Exact code for this caller on its first return. No obligation is
    placed on later visits to the same stack depth. -/
def Resumes (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) (fr : Raw.Frame Window) (depth : Nat) : Prop :=
  ∀ n z t, Live machine engine p f b n c s z t → t.saved.length = depth →
    (∀ r y a, r < n → Live machine engine p f b r c s y a → a.saved.length ≠ depth) →
      Current p sites fr.fid t.live.store fr.stack

def Saved (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) (frames : List (Raw.Frame Window)) : Prop :=
  ∀ pre fr tail, frames = pre ++ fr :: tail → Resumes p sites f b c s fr tail.length

def InvAt (p : Program) (sites : List Site) (f : Func) (b : Budget)
    (c : Config Window) (s : State) : Prop :=
  Current p sites c.live.fid s.live.store c.live.stack ∧ Saved p sites f b c s c.saved

theorem cons {y : Cont Window} :
    Stack p sites fid (y::k) ↔ Plain p sites fid y ∧ Stack p sites fid k := by simp [Stack]

theorem safe (prior : Stack p sites fid k) : Current p sites fid s k := by
  cases k with
  | nil => exact prior
  | cons y k =>
    cases y with
    | loop => exact .inl prior
    | block => exact ⟨.plain,(cons.mp prior).1,trivial,(cons.mp prior).2⟩

theorem crossing {i j : Nat} {cross : Bool}
    (later : Code p sites fid (.unequal i j cross) (machine.rest w))
    (tail : Tail p sites fid (.unequal i j cross) k) :
    Back p sites fid i j (.block w :: k) := by
  cases cross
  · exact .join later tail
  · exact .nested later tail

theorem resumedBlock {i j : Nat} (active : Distinct s i j) (tail : Back p sites fid i j k) :
    Current p sites fid s k := by
  cases tail with
  | done plain => exact safe plain
  | join code stack => exact ⟨_,code,active,stack⟩
  | nested code more => exact ⟨_,code,active,more⟩
  | repeatLoop cycle more => exact .inr ⟨_,_,active,cycle,more⟩

theorem popped (empty : Code p sites fid u []) (active : Active s u)
    (tail : Tail p sites fid u k) : Current p sites fid s k := by
  cases empty with
  | nil => exact safe tail
  | crossNil => exact resumedBlock active tail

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

#print axioms crossing
#print axioms resumedBlock
#print axioms popped
#print axioms opened
#print axioms jump
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
