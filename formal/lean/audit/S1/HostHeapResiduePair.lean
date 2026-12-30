import HostHeapResiduePath

/-! Pair only adjacent instructions and require the actual second
    operand to copy the first destination. The divisor is parsed
    from Core and compared against the array at the measured place. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def pair (p : Schema.Program) (f : Func) (st : Static.St) :
    StmtKind → StmtKind → Option Static.St
  | .Let mid (.Binary .Rem (.Copy src) (.Const (.Int k .Usize))),
      .BoundsCheck dst (.Copy i) q => do
    guard (i = mid)
    let d ← k.toInt?
    guard (0 < d ∧ d < 2^64)
    guard (Static.operand p f st (.Copy src) = some (.Int .Usize,st))
    guard (Calls.gentle f (reduceAt mid src k) && Calls.gentle f (measureAt dst i q))
    let u ← Static.atomic p f st (reduceAt mid src k)
    guard (Static.bind p f st mid (.Int .Usize) = some u)
    let len ← width p f u q
    guard (d ≤ (len : Int))
    Static.atomic p f u (measureAt dst i q)
  | _,_ => none

variable {obs : Obs} {j : Job obs} {n a b : Nat} {loc span : Span}
    {st v : Static.St} {op first : StmtKind}

theorem paired (ok : pair j.p j.f st first op = some v) :
    Borrow.Runs n j st [⟨first,a,loc⟩,⟨op,b,span⟩] ⟨some v,[]⟩ := by
  unfold pair at ok
  split at ok <;> try contradiction
  rename_i mid src k dst i q
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨_,rfl,d,parsed,_,⟨pos,small⟩,_,arg,_,⟨gentle,quiet⟩,u,one,_,bound,
    len,widthEq,_,size,two⟩ := ok
  have val : Full.constant (.Int k .Usize) = some (number d .Usize) := by
    have fit : Data.inRange .Usize d = true := by
      simp [Data.inRange,Data.signed,Data.bits]
      omega
    simp [Full.constant,parsed,fit,guard]
  intro s tick x h rest fuel le names ready atPC depth room
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,fetch,tail⟩ := Series.head atPC
  obtain ⟨t,z,step,valid,slot,lo,hi⟩ :=
    reduced names ready.frame.model arg val pos small bound
  obtain ⟨next,move⟩ := advanceSlot (k := h) (tick := tick)
    ready (by trivial) gentle one step fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨w,fetch',after⟩ := Series.head tail
  obtain ⟨final,issued,valid'⟩ :=
    measured valid next.frame.model two slot widthEq lo (Int.lt_of_lt_of_le hi size)
  obtain ⟨live,check⟩ := advanceSlot (k := h) (tick := tick+1)
    next (by trivial) quiet two issued fetch' (by omega)
  refine Borrow.Reach.one check rfl (Borrow.Reach.here ?_ ⟨valid',.inr ⟨w,rfl,after,v,rfl,live⟩⟩)
  change tick+1+1+fuel ≤ j.b.steps ∧ fuel ≤ s.stock.length
  constructor <;> omega

#print axioms paired
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
