import LoanLengthsPath
import BorrowCertJudgment

/-! Rule-2 length comparisons over original inventory syntax. A length
fact must occur under positive conjunctions. Each step through an earlier
binder needs a separate oriented equality in those same hypotheses. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
open NativeProof CoreJson EvidenceReplay Sequence.Certificates
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Address where
  root : Nat
  names : List String
  deriving DecidableEq

structure Cap where
  high : Nat
  strict : Bool
  deriving DecidableEq

def Cap.holds (w : Cap) (width : Nat) : Prop :=
  if w.strict then w.high < width else w.high ≤ width

instance (w : Cap) (width : Nat) : Decidable (w.holds width) := by
  unfold Cap.holds
  split <;> infer_instance

inductive Fact where
  | length (path : Address) (n : Nat)
  | alias (left right : Nat)
  deriving DecidableEq

def address : Nat → J → List String → Option Address
  | _+1,.arr [.str "var",.nat i],ns => some ⟨i,ns⟩
  | k+1,.arr [.str "proj",x,.str name],ns => address k x (name :: ns)
  | _,_,_ => none

def path : J → Option Address
  | .arr [.str "app",.str "Makoto.Seq.len",.arr [x]] => address 128 x []
  | _ => none

def literal : J → Option Nat
  | .arr [.str "int",.str s] => do
    let ds := s.toList
    guard (!ds.isEmpty && ds.all Char.isDigit && (ds.head? != some '0' || ds.length == 1))
    return ds.foldl (fun n c => 10*n + (c.toNat - 48)) 0
  | _ => none

def goal : J → Option (Address × Cap)
  | .arr [.str op,a,b] => do
    guard (op = "lt" ∨ op = "le")
    return (← path b,⟨← literal a,op == "lt"⟩)
  | _ => none

def atom : J → Option Fact
  | .arr [.str "eq",.arr [.str "var",.nat a],.arr [.str "var",.nat b]] => some (.alias a b)
  | .arr [.str "eq",x,y] => return .length (← path x) (← literal y)
  | _ => none

inductive Positive (fact : Fact) : J → Prop
  | found {x} : atom x = some fact → Positive fact x
  | left {x y} : Positive fact x → Positive fact (.arr [.str "and",x,y])
  | right {x y} : Positive fact y → Positive fact (.arr [.str "and",x,y])

def children : J → Option (J × J)
  | .arr [.str "and",x,y] => some (x,y)
  | _ => none

def flatten : Nat → J → List Fact
  | 0,_ => []
  | k+1,v =>
    match children v with
    | none => (atom v).toList
    | some (x,y) => flatten k x ++ flatten k y

private theorem pair {x y z : J} (h : children z = some (x,y)) :
    z = .arr [.str "and",x,y] := by
  unfold children at h
  split at h <;> cases h
  rfl

theorem present {n : Nat} {f : Fact} {j : J} (mem : f ∈ flatten n j) : Positive f j := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    rw [flatten] at mem
    split at mem
    · exact .found (by simpa using mem)
    · rename_i x y same
      rw [pair same]
      rcases List.mem_append.mp mem with left | right
      · exact .left (ih left)
      · exact .right (ih right)

def chain (names : List String) (n : Nat) : Nat → List Nat → List Fact
  | root,[] => [.length ⟨root,names⟩ n]
  | root,r::rest => .alias root r :: chain names n r rest

def denotes (sizes : Address → Nat) : Fact → Prop
  | .length p n => sizes p = n
  | .alias i j => ∀ names, sizes ⟨i,names⟩ = sizes ⟨j,names⟩

theorem identified {names : List String} {n root : Nat} {route : List Nat} {sizes : Address → Nat}
    (ok : ∀ f ∈ chain names n root route, denotes sizes f) : sizes ⟨root,names⟩ = n := by
  induction route generalizing root with
  | nil => exact ok _ List.mem_cons_self
  | cons x xs ih =>
    have same : ∀ ns, sizes ⟨root,ns⟩ = sizes ⟨x,ns⟩ := ok _ List.mem_cons_self
    exact (same _).trans (ih (fun f m => ok f (List.mem_cons_of_mem _ m)))

structure Source where
  binders : List String
  hyps : List J
  claim : J
  root : Nat
  via : List Nat

structure Ticket where
  raw : Source
  expected : Expected
  file : Bytes

def Source.required (a : Source) (l : Layout) := chain l.names l.width a.root a.via

def Source.valid (a : Source) (binder : String) (l : Layout) (w : Cap) :=
  decide (a.binders[a.root]? = some binder ∧ a.binders.Nodup ∧
    goal a.claim = some (⟨a.root,l.names⟩,w) ∧ w.holds l.width) &&
    a.via.all (fun j => decide (j < a.binders.length)) &&
    (a.required l).all fun f => decide (f ∈ a.hyps.flatMap (flatten 128))

def Ticket.check (t : Ticket) (id binder : String) (l : Layout) (w : Cap) : Option Unit :=
  let sel := if t.raw.via.isEmpty then EvidenceSource.Selector.bounds else .congruence
  replay (collapsed sel 0 (decide (id = t.expected.id) && t.raw.valid binder l w)) t.expected t.file

structure Selected (t : Ticket) (id binder : String) (l : Layout) (w : Cap) : Prop where
  identity : id = t.expected.id
  name : t.raw.binders[t.raw.root]? = some binder
  distinct : t.raw.binders.Nodup
  claim : goal t.raw.claim = some (⟨t.raw.root,l.names⟩,w)
  fits : w.holds l.width
  declared : ∀ j ∈ t.raw.via, j < t.raw.binders.length
  original : ∀ f ∈ t.raw.required l, ∃ j ∈ t.raw.hyps, Positive f j
  interpretation : ∀ sizes, (∀ f ∈ t.raw.required l, denotes sizes f) →
    w.holds (sizes ⟨t.raw.root,l.names⟩)

theorem select {t : Ticket} {id binder : String} {l : Layout} {w : Cap}
    (ok : t.check id binder l w = some ()) : Selected t id binder l w := by
  have ready := side ok
  simp only [collapsed,Source.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ready
  rcases ready with ⟨named,⟨⟨bound,unique,claim,fit⟩,declared⟩,facts⟩
  refine ⟨named,bound,unique,claim,fit,declared,?_,?_⟩
  · intro f needed
    obtain ⟨j,member,origin⟩ := List.mem_flatMap.mp (facts f needed)
    exact ⟨j,member,present origin⟩
  · intro sizes holds
    rw [identified holds]
    exact fit

end Makoto.S1.Loans.Nested.Borrow.Lengths
