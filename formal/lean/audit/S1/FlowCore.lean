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
      (rank : Formula) (body : Stmt)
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
  deriving DecidableEq

inductive Item where
  | external
  | entry
  | proc (f : Proc)
  deriving DecidableEq

abbrev Table := List Item

end Makoto.S1.Bridge
