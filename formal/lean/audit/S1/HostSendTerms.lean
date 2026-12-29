import HostWindowRows

/-! Obligation templates for a counted send loop. The report stores the
    attempt count, acknowledged bytes and last host status. Match terms
    with their exact versions, types and field indices. -/
namespace Makoto.S1.HostLive.StaticFlow.SendRows
open Schema Raw Full Goal
set_option autoImplicit false

structure Layout where
  target : Term
  progress : Nat
  base : Nat

def echo : Layout := ⟨.var (.free 2 (.Int .Usize)),0,3⟩

namespace Layout
def u (x : Layout) (i : Nat) := Term.var (.free (x.base+i) (.Int .Usize))
def z (x : Layout) (i : Nat) := Term.var (.free (x.base+i) (.Int .I64))
def b (x : Layout) (i : Nat) := Term.var (.free (x.base+i) .Bool)
def r (x : Layout) (i : Nat) := Term.var (.free (x.base+i) (.Struct x.progress))
def field (x : Layout) (i : Nat) (r : Term) := Term.field x.progress i r
def put (x : Layout) (i : Nat) (r v : Term) := Term.update x.progress i r v
end Layout

def plus (a b : Term) := Term.bin .add a b
def minus (a b : Term) := Term.bin .sub a b
def positive (a : Term) := Term.bin .gt a (.int 0)

def initial (x : Layout) : List Term :=
  [x.target.range .Usize,
   (((x.field 0 (x.r 0)).eq (.int 0)).and ((x.field 1 (x.r 0)).eq (.int 0))).and
     ((x.field 2 (x.r 0)).eq (.int 0)),
   (x.u 1).eq (.int 0)]

def invariants (x : Layout) (pos report : Term) : List Term :=
  let count := x.field 0 report
  let last := x.field 2 report
  [(pos.le x.target).and ((x.field 1 report).eq pos),
   count.le pos,
   (pos.eq (.int 0)).imp (last.eq (.int 0)),
   (positive pos).imp (((positive count).and (positive last)).and (last.le pos))]

def guard (x : Layout) (running : Bool) : List Term :=
  [(x.b 4).eq (.test false ((x.u 3).lt x.target)), (x.b 4).eq (if running then .yes else .no)]

def start (x : Layout) : List Term :=
  [x.target.range .Usize,(x.u 3).range .Usize,
   ((x.u 3).le x.target).and ((x.field 1 (x.r 2)).eq (x.u 3)),
   (x.field 0 (x.r 2)).le (x.u 3)] ++ guard x true

def loaded (x : Layout) : List Term :=
  [(x.u 9).eq (x.field 0 (x.r 2)), (x.u 9).range .Usize]

def written (x : Layout) : List Term :=
  loaded x ++
  [(x.u 10).eq (plus (x.u 9) (.int 1)),
   (x.r 11).eq (x.put 0 (x.r 2) (x.u 10)),
   (x.r 12).eq (x.put 2 (x.r 11) (x.z 8))]

def replied (x : Layout) (stop : Bool) : List Term :=
  [(x.u 5).eq (minus x.target (x.u 3)),
   .bin .or (((Term.int (-4095)).le (x.z 6)).and ((x.z 6).le (.int (-1))))
     (((Term.int 0).le (x.z 6)).and ((x.z 6).le (x.u 5))),
   (x.z 7).eq (x.z 6),(x.z 8).eq (x.z 7),
   (x.b 13).eq (.test false ((x.z 8).le (.int 0))),
   (x.b 13).eq (if stop then .yes else .no)]

def increment (x : Layout) : List Term :=
  start x ++ replied x false ++ [(x.u 14).eq (x.z 8)]

def advanced (x : Layout) : List Term :=
  increment x ++ written x ++
  [(x.u 15).eq (plus (x.u 3) (x.u 14)), (x.u 16).eq (x.u 15),
   (x.r 17).eq (x.put 1 (x.r 12) (x.u 16))]

def termination (x : Layout) : Term :=
  let before := minus x.target (x.u 3)
  ((Term.int 0).le before).and ((minus x.target (x.u 16)).lt before)

def reportShape (x : Layout) : Term :=
  let data := x.r 2
  ((x.field 0 data).range .Usize).and
    (((x.field 1 data).range .Usize).and ((x.field 2 data).range .I64))

def exitFacts (x : Layout) : List Term :=
  [(x.u 3).range .Usize, reportShape x] ++ invariants x (x.u 3) (x.r 2) ++ guard x false

def ensures (x : Layout) (pos report : Term) : List Term :=
  let count := x.field 0 report
  let last := x.field 2 report
  [(pos.le x.target).and ((x.field 1 report).eq pos),
   (x.target.eq (.int 0)).imp ((count.eq (.int 0)).and (last.eq (.int 0))),
   (positive x.target).imp (positive count),
   (pos.lt x.target).imp
      ((((Term.int (-4095)).le last).and (last.le (.int 0))).and (count.le (plus pos (.int 1)))),
   ((pos.eq x.target).and (positive x.target)).imp
      (((positive last).and (last.le pos)).and (count.le pos))]

def shape (p : Schema.Program) (x : Layout) : Bool :=
  match p.types[x.progress]? with
  | some (.Struct d) => decide (d.fields.map (·.ty) = [.Int .Usize,.Int .Usize,.Int .I64])
  | _ => false

def free (x : Layout) (g : Obligation) : Bool :=
  decide (Name.free (x.base+2) (.Struct x.progress) ∈ g.binders.map Var.name ∧
    Name.free (x.base+3) (.Int .Usize) ∈ g.binders.map Var.name)

abbrev Group := List Term × List Term

def initRows (x : Layout) : Group := (initial x,invariants x (x.u 1) (x.r 0))

def groups (x : Layout) : List Group :=
  [(advanced x,invariants x (x.u 16) (x.r 17) ++ [termination x]),
   (start x,[(minus x.target (x.u 3)).range .Usize]),
   (start x ++ loaded x,[(plus (x.u 9) (.int 1)).range .Usize]),
   (start x ++ written x ++ replied x true,ensures x (x.u 3) (x.r 12)),
   (start x ++ replied x false,[(x.z 8).range .Usize]),
   (increment x,[(plus (x.u 3) (x.u 14)).range .Usize]),
   (exitFacts x,ensures x (x.u 3) (x.r 2))]

def applies (g : Obligation) (group : Group) : Bool :=
  decide (g.claim ∈ group.2) && group.1.all fun t => decide (t ∈ g.hyps)

def accepts (p : Schema.Program) (x : Layout) (g : Obligation) : Bool :=
  applies g (initRows x) || (shape p x && free x g && (groups x).any (applies g))

end Makoto.S1.HostLive.StaticFlow.SendRows
