import HostProjectedLengthFlow

/-! The checked extent is the row read by the real instruction.
    Fixed-size projections continue to use the scalar range rule. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

def relation (rel : Links) (o : Schema.Operand) (q : Schema.Place) : Bool :=
  q.proj.isEmpty && decide (q.localId ∉ Calls.moved o) &&
    (operand o).any fun l => rel l q.localId

def relative (rel : Links) : Spine Window → Bool
  | .block x::_ => match machine.fetch x with
    | some (⟨.BoundsCheck _ o q,_,_⟩,_) => relation rel o q
    | _ => false
  | _ => false

def siteOK (p : Schema.Program) (c : Config Window) (facts : Ranges.Facts) (rel : Links) :=
  Ranges.current p c facts || relative rel c.live.stack

theorem contained {q : Schema.Place} (h : Valid s rel)
    (test : relation rel o q = true) : ¬ OutOfRange s o q := by
  rintro ⟨x,t,w,read,row,bad⟩
  obtain ⟨j,proj⟩ := q
  simp only [relation,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,
    Option.any_eq_true] at test
  obtain ⟨⟨rfl,apart⟩,l,slot,pass⟩ := test
  obtain ⟨old,valid,len,_⟩ := rootRow row
  have root := (Calls.operandSame apart read).2.symm.trans old
  rw [len] at bad
  exact bad (h l j x _ pass ⟨_,sourceSlot slot read,rfl⟩ ⟨_,root,valid,rfl⟩)

theorem noBounds {facts : Ranges.Facts} (ready : CallsFlow.Ready p ids root a c m)
    (holds : Ranges.Valid m.host.calls.live.store facts)
    (links : Valid m.host.calls.live.store rel)
    (checked : siteOK p c facts rel = true) : ¬ Flow.Bad c m := by
  rcases Bool.or_eq_true_iff.mp checked with old | extra
  · exact Ranges.noBounds ready holds old
  rintro ⟨_,x,_,_,_,_,top,found,_,o,q,rfl,outside⟩
  simp only [relative,top,found] at extra
  exact contained links extra outside

#print axioms contained
#print axioms noBounds
end Makoto.S1.HostReserve.Projected.Lengths
