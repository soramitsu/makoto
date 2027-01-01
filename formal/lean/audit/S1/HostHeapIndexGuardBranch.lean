import HostHeapIndexGuardArm

/-! The tested slot, index and destination come from the decoded
    guard and measurement. The fallback is checked from the original
    post-comparison state without a ticket for this access. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def recognize (p : Schema.Program) (f : Func) (visit : Unwind.Scan) (st : Static.St) :
    StmtKind → StmtKind → Option Static.Out
  | .Let flag (.Binary .Lt (.Copy src) (.Const (.Int k .Usize))),
      .If (.Copy test) (⟨.BoundsCheck dst (.Copy idx) q,site,loc⟩::yes) no => do
    guard (flag = test ∧ idx = src ∧ src ≠ flag)
    let d ← k.toInt?
    guard (0 < d ∧ d < 2^64)
    guard (Static.operand p f st (.Copy src) = some (.Int .Usize,st))
    guard (Calls.gentle f (testAt flag src k))
    let u ← Static.atomic p f st (testAt flag src k)
    guard (Static.bind p f st flag .Bool = some u)
    guard (Static.operand p f u (.Copy test) = some (.Bool,u))
    guard (Calls.gentle f (.If (.Copy test) (guardedArm idx dst q site loc yes) no))
    guard (Calls.gentle f (Residue.measureAt dst idx q))
    let len ← Residue.width p f u q
    guard (d ≤ (len : Int))
    let v ← Static.atomic p f u (Residue.measureAt dst idx q)
    let left ← visit v yes
    let right ← visit u no
    return merged [left,right]
  | _,_ => none

variable {obs : Obs} {j : Job obs} {st : Static.St} {visit : Unwind.Scan}
    {a b n : Nat} {sp z : Span} {cmp br : StmtKind} {out : Static.Out}

theorem recognized (sub : Borrow.Sound n j visit)
    (ok : recognize j.p j.f visit st cmp br = some out) :
    Borrow.Runs n j st [⟨cmp,a,sp⟩,⟨br,b,z⟩] out := by
  unfold recognize at ok
  split at ok <;> try contradiction
  rename_i flag src k test dst idx q site loc yes no
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨rfl,rfl,ne⟩,d,parsed,_,⟨pos,small⟩,_,arg,_,quiet,u,one,_,bound,
    _,_,_,guarded,_,gentle,len,extent,_,size,v,two,left,accept,right,refuse,rfl⟩ := ok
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
  obtain ⟨t,i,step,valid,slot,lo,value⟩ :=
    compared names ready.frame.model arg val ne bound
  obtain ⟨next,move⟩ := Residue.advanceSlot (k := h) (tick := tick)
    ready (by trivial) quiet one step fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨w,found,after⟩ := Series.head tail
  let mid := put s 0 s.stock t
  have take := selected next guarded value
  have enough : Room j (tick+1+1) mid fuel :=
    ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  by_cases fits : i < d
  · rw [decide_eq_true fits] at take
    have start : j.path 1 (tick+1) (.block y::h) mid (tick+1+1)
        (.block (machine.start (guardedArm idx dst q site loc yes))::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (entered gentle two slot extent lo (Int.lt_of_lt_of_le fits size) (sub accept)
        (by omega : fuel ≤ n) valid next (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩
  · rw [decide_eq_false fits] at take
    have start : j.path 1 (tick+1) (.block y::h) mid (tick+1+1)
        (.block (machine.start no)::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (Borrow.close (sub refuse) (by omega : fuel ≤ n) valid next
        (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩

#print axioms recognized
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
