import HostWindowRows

/-! Sufficient premises for the projected connection handler. Match the
    generated variable IDs, types and claims, including the signed-offset
    receiver and the frame helper's exact range loan. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoServeRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false

def size (i : Nat) := Term.var (.free i (.Int .Usize))
def count (i : Nat) := Term.var (.free i (.Int .U64))
def flag (i : Nat) := Term.var (.free i .Bool)
def array := Term.var (.free 29 (.Array (.Int .U8) 4096))
def cap := Term.int 4096
def sentinel := Term.int 18446744073709551615
def plus (a b : Term) := Term.bin .add a b
def minus (a b : Term) := Term.bin .sub a b
def unsigned (t : Term) := ((Term.int 0).le t).and (t.le sentinel)

def first : Rule := ⟨[(size 5).eq (.int 0)], (size 5).le cap⟩

def bounded : List Term :=
  [(flag 11).eq (.test false ((count 10).lt (.int 1000000))), (flag 11).eq .yes]

def bump : Rule := ⟨unsigned (count 10) :: bounded, unsigned (plus (count 10) (.int 1))⟩

def outerRank : Rule :=
  let before := minus (.int 1000000) (count 10)
  ⟨bounded ++ [(count 12).eq (plus (count 10) (.int 1)), (count 13).eq (count 12)],
   ((Term.int 0).le before).and ((minus (.int 1000000) (count 13)).lt before)⟩

def capacity : Rule := ⟨[unsigned (size 9), (size 9).le cap], unsigned (minus cap (size 9))⟩

def received : List Term :=
  [unsigned (size 9), (size 15).eq (minus cap (size 9)),
   .bin .or (((Term.int (-4095)).le (signed 16)).and ((signed 16).le (.int (-1))))
     (((Term.int 0).le (signed 16)).and ((signed 16).le (size 15))),
   (signed 20).eq (signed 16), (signed 21).eq (signed 20),
   (flag 22).eq (.test false ((signed 21).le (.int 0))), (flag 22).eq .no]

def convert : Rule := ⟨received, unsigned (signed 21)⟩
def sum : Rule := ⟨(size 23).eq (signed 21) :: received, unsigned (plus (size 9) (size 23))⟩
def innerStart : Rule :=
  ⟨[(size 24).eq (plus (size 9) (size 23)), (size 25).eq (size 24), (count 27).eq (.int 0)] ++
    sum.premises, (plus (count 27) (size 25)).le cap⟩

def room : List Term := [unsigned (count 31), (plus (count 31) (size 30)).le cap]
def outerPreserved : Rule := ⟨room,(size 30).le cap⟩
def lower : Rule := ⟨[unsigned (size 30)],(Term.int 0).le (size 30)⟩
def upper : Rule :=
  let x := Term.var (.bound 0)
  let wf := (array.len.eq cap).and (.forEach 0 .MathInt [.le (.int 0) x, .lt x cap]
    ((Term.get (.Int .U8) array x).range .U8))
  ⟨wf :: room,(size 30).le array.len⟩

def frame : List Term :=
  [(size 34).eq (.int 0), (size 35).eq (size 30), unsigned (size 35), (size 35).le array.len,
   .bin .or ((size 36).eq sentinel)
     (((size 36).le (.len (.loan array (size 34) (size 35)))).and ((size 36).le cap)),
   (size 37).eq (size 36), (size 38).eq (size 37), unsigned (size 38),
   (flag 40).eq (.test false ((size 38).eq sentinel)), (flag 40).eq .no]

def send : Rule := ⟨frame, (size 38).le array.len⟩
def shift : Rule := ⟨frame, ((size 38).le (size 30)).and ((size 30).le array.len)⟩
def remaining : Rule := ⟨unsigned (size 30) :: frame, unsigned (minus (size 30) (size 38))⟩

def report : Rule :=
  let r := Term.var (.free 42 (.Struct 0))
  let zero := Term.int 0
  let init := Term.node (.Struct 0) .record (.cons zero (.cons zero (.cons zero .nil)))
  ⟨[r.eq init], (((Term.field 0 0 r).eq zero).and ((Term.field 0 1 r).eq zero)).and
    ((Term.field 0 2 r).eq zero)⟩

def sent : List Term :=
  [((size 43).le (size 38)).and ((Term.field 0 1 (.var (.free 44 (.Struct 0)))).eq (size 43)),
   (size 46).eq (size 43), (size 47).eq (size 46), (count 48).eq (size 47)]

def widen : Rule := ⟨[unsigned (size 47)],unsigned (size 47)⟩
def advance : Rule :=
  ⟨unsigned (count 48) :: room ++ sent ++ frame, unsigned (plus (count 31) (count 48))⟩
def moved : List Term :=
  [(size 55).eq (minus (size 30) (size 38)), (size 56).eq (size 55)]
def innerPreserved : Rule :=
  ⟨[(count 49).eq (plus (count 31) (count 48)),(count 50).eq (count 49)] ++ moved ++ room ++ sent,
    (plus (count 50) (size 56)).le cap⟩

def innerRank : Rule :=
  ⟨[unsigned (size 30), unsigned (size 38), (flag 39).eq (.test false ((size 38).eq (.int 0))),
    (flag 39).eq .no] ++ moved,
    ((Term.int 0).le (size 30)).and ((size 56).lt (size 30))⟩

def lock : Rule :=
  let stats := Term.var (.free 60 (.Struct 1))
  let recv := Term.field 1 0 stats
  let sent := Term.field 1 1 stats
  ⟨[((unsigned recv).and (unsigned sent)).and (sent.le recv)],sent.le recv⟩

def rules : List Rule := [first,outerPreserved,outerRank,bump,capacity,convert,sum,innerStart,
  innerPreserved,lower,upper,send,report,widen,advance,shift,remaining,lock]

def accepts (g : Obligation) : Bool :=
  rules.any (applies g) ||
    (applies g innerRank && decide (Name.free 38 (.Int .Usize) ∈ g.binders.map Var.name))

theorem accepts_iff {g : Obligation} : accepts g = true ↔
    (∃ r ∈ rules, applies g r = true) ∨
    (applies g innerRank = true ∧ Name.free 38 (.Int .Usize) ∈ g.binders.map Var.name) := by
  simp only [accepts,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

end Makoto.S1.HostLive.StaticFlow.EchoServeRows
