import HostHeapApartArm

/-! The accepted arm starts with the direct call. A false comparison
    grants no separation facts. Check both arms and every nested call. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def recognize (p : Schema.Program) (f : Func) (ids : List Nat) (visit : Unwind.Scan)
    (st : Static.St) : StmtKind → StmtKind → Option Static.Out
  | .Let flag (.Binary op (.Copy i) (.Copy j)),
      .If (.Copy cond) (⟨.Call dst (.Fn fid) args ghosts,site,loc⟩::yes) no => do
    guard (flag = cond ∧ i ≠ flag ∧ j ≠ flag ∧ fid ∈ ids)
    guard (distinguishes op)
    guard ((Calls.duties args).all (covered i j))
    guard (Static.operand p f st (.Copy i) = some (.Int .Usize,st))
    guard (Static.operand p f st (.Copy j) = some (.Int .Usize,st))
    guard (Calls.gentle f (guardAt op flag i j))
    let u ← Static.atomic p f st (guardAt op flag i j)
    guard (Static.bind p f st flag .Bool = some u)
    guard (Static.operand p f u (.Copy cond) = some (.Bool,u))
    guard (Calls.gentle f (.If (.Copy cond) (loan dst fid args ghosts site loc yes) no))
    let g ← p.fns[fid]?
    guard (g.intrinsic.isNone && Calls.gentle f (.Call dst (.Fn fid) args ghosts))
    let v ← Calls.callee (Calls.placesWith true) p f u dst fid args ghosts
    let left ← visit v yes
    let right ← visit u no
    return merged [left,right]
  | _,_ => none

variable {obs : Obs} {job : Job obs} {st : Static.St} {visit : Unwind.Scan}
    {a b n : Nat} {sp z : Span} {cmp br : StmtKind} {out : Static.Out} {ids : List Nat}

theorem recognized (calls : Borrow.Issued obs job.p ids n) (sub : Borrow.Sound (n+1) job visit)
    (ok : recognize job.p job.f ids visit st cmp br = some out) :
    Borrow.Runs (n+1) job st [⟨cmp,a,sp⟩,⟨br,b,z⟩] out := by
  unfold recognize at ok
  split at ok <;> try contradiction
  rename_i flag op i j cond dst fid args ghosts site loc yes no
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,⟨same,ne,ne',mem⟩,_,test,_,duty,_,l,_,r,_,quiet,u,one,_,bound,_,_,_,guarded,
    g,fn,_,⟨plain,gentle⟩,v,edge,left,accept,right,refuse,rfl⟩ := ok
  subst cond
  intro s tick x h rest fuel le names ready atPC depth room
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,fetch,tail⟩ := Series.head atPC
  obtain ⟨t,b,step,valid,value,separate⟩ :=
    tested names ready.frame.model l r ne ne' test bound
  obtain ⟨next,move⟩ := Residue.advanceSlot (k := h) (tick := tick)
    ready (by trivial) quiet one step fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  cases fuel
  · exact Borrow.Reach.zero
  rename_i fuel
  obtain ⟨w,found,after⟩ := Series.head tail
  let mid := put s 0 s.stock t
  have take := IndexGuard.selected next guarded value
  have enough : Room job (tick+1+1) mid fuel :=
    ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  cases b with
  | true =>
    have start : job.path 1 (tick+1) (.block y::h) mid (tick+1+1)
        (.block (machine.start (loan dst fid args ghosts site loc yes))::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (borrowed fn plain gentle edge (calls mem fn) (disjoint duty (separate rfl)) (sub accept)
        (by omega : fuel ≤ n+1) valid next (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩
  | false =>
    have start : job.path 1 (tick+1) (.block y::h) mid (tick+1+1)
        (.block (machine.start no)::.block w::h) mid :=
      Fork.push found take next.frame.shape rfl rfl (by omega)
    refine Borrow.Reach.one start rfl (Borrow.Reach.bind
      (Borrow.close (sub refuse) (by omega : fuel ≤ n+1) valid next
        (by omega) enough (.block w::h)) ?_)
    intro m at' k r _ space post
    exact Borrow.Reach.here space ⟨post.1,joined (by simp) after post.2⟩

#print axioms recognized
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
