import HostProjectedFlowBranch

/-! A checked raw continuation is never stuck. Finite search depth
    has disappeared from the semantics of the active continuation. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

theorem time {stmt : Schema.Stmt}
    (found : machine.fetch x = some (stmt,y))
    (paid : spent machine a.budget (cursor a.fid tick (.block x::k)) = false) :
    tick < a.budget.steps := by
  simp [spent,cursor,found] at paid
  exact paid

theorem block (decl : Calls.declared p f = true) (ctx : Context p f a st m)
    (pos : machine.rest x = code) (src : Code p f st code post)
    (next : ∀ v, post = some v → Route p f v k)
    (paid : spent machine a.budget (cursor a.fid tick (.block x::k)) = false)
    (stock : 0 < m.stock.length) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  cases src with
  | empty => exact pop ctx pos (next _ rfl) tick
  | stop leave =>
    obtain ⟨_,found,_⟩ := Series.head pos
    exact finish ctx decl found leave (time found paid) _
  | atom pass rest =>
    obtain ⟨_,found,after⟩ := Series.head pos
    exact atomic ctx decl found pass (.block .refl (after.symm ▸ rest) next) (time found paid) stock
  | fork quiet tested left right a b rest =>
    obtain ⟨y,found,after⟩ := Series.head pos
    apply fork ctx decl found quiet tested _ _ (time found paid)
    · exact beginBlock left (.block a (after.symm ▸ rest) next)
    · exact beginBlock right (.block b (after.symm ▸ rest) next)
  | loop start head test body stable rest =>
    obtain ⟨y,found,after⟩ := Series.head pos
    exact enter ctx found start ⟨head,test,body,stable⟩
      (.block .refl (after.symm ▸ rest) next) (time found paid)

theorem progress (decl : Calls.declared p f = true) (ready : Ready p f a c m)
    (paid : spent machine a.budget c = false) (stock : 0 < m.stock.length) :
    Step p f a c m := by
  obtain ⟨st,k,tick,rfl,ctx,route⟩ := ready
  cases route with
  | block sub code next => exact block decl (weaker ctx sub) rfl code next paid stock
  | top cycle next =>
    simp [spent,cursor] at paid
    exact top ctx cycle next paid _
  | head cycle next => exact choose ctx decl cycle next tick
  | body cycle next => exact repeatAt ctx cycle next tick

#print axioms time
#print axioms block
#print axioms progress
end Makoto.S1.HostReserve.Projected.Flow
