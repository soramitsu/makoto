import Std

namespace Makoto.S1.Bridge

inductive Arg where
  | reg (i : Nat)
  | num (k : Nat)
  | flag (b : Bool)
  deriving DecidableEq

inductive Bin where
  | add | sub | mul | eq | ne | lt | le | gt | ge
  deriving DecidableEq

inductive Formula where
  | reg (i : Nat)
  | result
  | num (k : Nat)
  | binary (op : Bin) (l r : Formula)
  | both (l r : Formula)
  deriving DecidableEq

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | put (site dst : Nat) (x : Arg)
  | binary (site dst : Nat) (op : Bin) (x y : Arg)
  | call (site dst callee : Nat) (args : List Arg)
  | check (site : Nat) (prop : Formula)
  | branch (site : Nat) (test : Arg) (yes no : Stmt)
  | loop (site : Nat) (head : Stmt) (test : Arg) (invs : List Formula)
      (rank : List Formula) (body : Stmt)
  | brk (site depth : Nat)
  | cont (site depth : Nat)
  | ret (site : Nat) (x : Arg)
  deriving DecidableEq

inductive Origin where
  | source (name : String) (shadow : Nat)
  | temp (i : Nat)
  deriving DecidableEq

structure Slot where
  origin : Origin
  isBool : Bool
  deriving DecidableEq

structure Proc where
  name : String
  locals : List Slot
  arity : Nat
  requires : List Formula
  ensures : List Formula
  body : Stmt
  rank : Option (List Formula) := none
  deriving DecidableEq

inductive Item where
  | external
  | entry
  | proc (f : Proc)
  deriving DecidableEq

abbrev Table := List Item

def callSites : Stmt → List (Nat × Nat)
  | .call _ _ target xs => [(target,xs.length)]
  | .seq a b | .branch _ _ a b | .loop _ a _ _ _ b => callSites a ++ callSites b
  | _ => []

private def callees : Item → List Nat
  | .proc f => (callSites f.body).map Prod.fst
  | _ => []

-- Propagate the longest non-self call paths, one edge per round. An
-- acyclic table has no such path of length at least the table size.
-- Every edge is checked independently against the resulting numbers.
private def relax (edges : List (List Nat × Nat)) (levels : List Nat) : List Nat :=
  edges.map fun (targets,i) => targets.foldl (fun level j =>
    if j = i then level else max level ((levels[j]?).getD 0 + 1)) 0

def graphPriority {α : Type} (ds : List α) (callees : α → List Nat) (id : Nat) : Nat :=
  let edges := (ds.map callees).zipIdx
  -- Reuse the existing order when no procedure calls a later one.
  if edges.all (fun (targets,i) => targets.all (fun j => decide (j ≤ i))) then id
  else
    let levels := (List.range ds.length).foldl (fun prev _ => relax edges prev)
      (List.replicate ds.length 0)
    (levels[id]?).getD 0

def priority (ds : Table) := graphPriority ds callees

end Makoto.S1.Bridge
