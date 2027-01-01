import HostHeapMeasuredArm

/-! Match the same place, measured slot and tested index in the decoded
    instructions. Check the fallback without issuing the ticket. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open IndexGuard (guardedArm)

def recognize (p : Schema.Program) (f : Func) (visit : Unwind.Scan) (st : Static.St) :
    StmtKind → StmtKind → StmtKind → Option Static.Out
  | .Let len (.Len row), .Let flag (.Binary .Lt (.Copy src) (.Copy size)),
      .If (.Copy test) (⟨.BoundsCheck dst (.Copy idx) q,site,loc⟩::yes) no => do
    guard (row = q ∧ len = size ∧ flag = test ∧ idx = src ∧ src ≠ flag ∧ src ≠ len)
    guard (away q len && away q flag)
    guard (Calls.gentle f (.Let len (.Len q)))
    let r ← Static.atomic p f st (.Let len (.Len q))
    guard (Static.operand p f r (.Copy src) = some (.Int .Usize,r))
    guard (Calls.gentle f (compareAt flag src len))
    let u ← Static.atomic p f r (compareAt flag src len)
    guard (Static.bind p f r flag .Bool = some u)
    guard (Static.operand p f u (.Copy test) = some (.Bool,u))
    guard (Calls.gentle f (.If (.Copy test) (guardedArm idx dst q site loc yes) no))
    guard (Calls.gentle f (Residue.measureAt dst idx q))
    let v ← Static.atomic p f u (Residue.measureAt dst idx q)
    let left ← visit v yes
    let right ← visit u no
    return merged [left,right]
  | _,_,_ => none

variable {obs : Obs} {j : Job obs} {st : Static.St} {visit : Unwind.Scan}
    {a b c n : Nat} {sp z loc : Span} {lenOp cmp br : StmtKind} {out : Static.Out}

theorem recognized (sub : Borrow.Sound n j visit)
    (ok : recognize j.p j.f visit st lenOp cmp br = some out) :
    Borrow.Runs n j st [⟨lenOp,c,loc⟩,⟨cmp,a,sp⟩,⟨br,b,z⟩] out := by
  unfold recognize at ok
  split at ok <;> try contradiction
  rename_i len row flag src size test dst idx q site at' yes no
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,⟨rowEq,sizeEq,testEq,idxEq,ne,_⟩,_,⟨free,apart⟩,_,plain,r,first,_,arg,_,quiet,u,one,
    _,bound,_,_,_,guarded,_,gentle,v,two,left,accept,right,refuse,rfl⟩ := ok
  subst row size test src
  intro s tick x h rest fuel le names ready atPC depth room
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨time,stock⟩ := room
  obtain ⟨z',head,second⟩ := Series.head atPC
  obtain ⟨store,d,read,valid,readLen,width⟩ := measured names ready.frame.model first free
  obtain ⟨ready,step⟩ := Residue.advanceSlot (k := h) (tick := tick)
    ready (by trivial) plain first read head (by omega)
  refine Borrow.Reach.one step rfl ?_
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  let startMem := put s 0 s.stock store
  obtain ⟨y,fetch,tail⟩ := Series.head second
  obtain ⟨t,i,step,valid,slot,lo,value,extent⟩ :=
    compared valid ready.frame.model arg readLen width apart ne bound
  obtain ⟨next,move⟩ := Residue.advanceSlot (k := h) (tick := tick+1)
    ready (by trivial) quiet one step fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨w,found,after⟩ := Series.head tail
  let mid := put startMem 0 startMem.stock t
  have take := IndexGuard.selected next guarded value
  have enough : Room j (tick+2+1) mid fuel :=
    ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  by_cases fits : i < d
  · rw [decide_eq_true fits] at take
    have start : j.path 1 (tick+2) (.block y::h) mid (tick+2+1)
        (.block (machine.start (guardedArm idx dst q site at' yes))::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (entered gentle two slot extent lo fits (sub accept)
        (by omega : fuel ≤ n) valid next (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩
  · rw [decide_eq_false fits] at take
    have start : j.path 1 (tick+2) (.block y::h) mid (tick+2+1)
        (.block (machine.start no)::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (Borrow.close (sub refuse) (by omega : fuel ≤ n) valid next
        (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩

#print axioms recognized
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
