import HostProjectedCallsControl

/-! A new activation can always start a checked body when there is
    space. A return can always continue a checked suspended caller.
    The family check suffices at every dynamic recursion depth. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

theorem block (table : Family p ids) (h : Active p ids root a f L st fid saved m)
    (pos : machine.rest x = code) (src : Code p ids f st code post)
    (next : ∀ v, post = some v → Route p ids f v k)
    (paid : spent machine a.budget (pc fid saved tick (.block x::k)) = false)
    (stock : 0 < m.stock.length) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  obtain ⟨d,pass⟩ := src
  cases code with
  | nil =>
    rw [check] at pass
    cases pass
    exact pop h pos (next _ rfl) tick
  | cons stmt tail =>
    obtain ⟨op,site,loc⟩ := stmt
    obtain ⟨y,found,after⟩ := Series.head pos
    have room : tick < a.budget.steps := by simpa [spent,pc,frame,found] using paid
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [check] at pass
      split at pass
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at pass
        obtain ⟨_,quiet,_,read,_,left,_,right,rest⟩ := pass
        apply fork h found quiet (Flow.tested read) _ _ room
        · exact beginBlock ⟨d,Flow.continued left⟩
            (.block Static.mergeLeft ⟨d,after.symm ▸ rest⟩ next)
        · exact beginBlock ⟨d,Flow.continued right⟩
            (.block Static.mergeRight ⟨d,after.symm ▸ rest⟩ next)
      · rename_i head c clauses measures loopBody flag
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
        obtain ⟨r,settled,_,leave,rest⟩ := pass
        obtain ⟨inv,u,v,back,only,start,hh,read,bb,stable⟩ := Flow.invariant settled
        rw [only] at leave
        cases leave
        exact enterLoop (l := ⟨site,head,c,clauses,measures,loopBody⟩) h found start
          ⟨⟨d,hh⟩,read,⟨d,bb⟩,stable⟩ (.block .refl ⟨d,after.symm ▸ rest⟩ next) room
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
          Bool.and_eq_true] at pass
        obtain ⟨_,⟨_,leave⟩,_⟩ := pass
        exact finish h found leave room k
      obtain ⟨_,localOk,rest⟩ := Option.bind_eq_some_iff.mp pass
      exact atomic table h found localOk (.block .refl ⟨d,after.symm ▸ rest⟩ next) room stock

theorem progress (table : Family p ids) (ready : Ready p ids root a c m)
    (paid : spent machine a.budget c = false) (stock : 0 < m.stock.length) :
    Step p ids root a c m := by
  obtain ⟨f,L,st,fid,saved,tick,k,rfl,h,route⟩ := ready
  cases route with
  | block sub code next => exact block table (h.weaken sub) rfl code next paid stock
  | top cycle next =>
    simp [spent,pc,frame] at paid
    exact top h cycle next paid _
  | head cycle next => exact choose h cycle next tick
  | body cycle next => exact repeatAt h cycle next tick

#print axioms block
#print axioms progress
end Makoto.S1.HostReserve.Projected.CallsFlow
