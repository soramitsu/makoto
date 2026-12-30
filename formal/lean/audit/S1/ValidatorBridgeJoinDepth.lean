import ValidatorBridgeJoinDeep
import ValidatorBridgeJoinHandles

/-! The same trace construction covers ordinary calls, host calls
    and the separate Echo initialization rules. Require both passes
    to agree at every exit, including its depth and statement site. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full HostLive Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

abbrev Key := Nat × Nat
abbrev Event := Key × Option Flow.Init

def key (x : Row) : Key := (x.1,x.2.1)
def exitRow (x : Row) := x.2.2

def collect (p : Schema.Program) (f : Func) (a b : Action) (n : Nat) (code : Block) :
    Option (List Event) := do
  let s := Static.begin f
  let (x,rows) ← (trace p f a n 0 code s).run
  guard (x.next.isNone && x.exits.isEmpty)
  let (y,shadow) ← (trace p f b n 0 code s).run
  guard (y.next.isNone && y.exits.isEmpty)
  guard (rows.map key = shadow.map key)
  let data ← Observation.history p f [] (rows.map exitRow) (shadow.map exitRow)
  return (rows.map key).zip data

def marked (p : Schema.Program) (f : Func) (r : Route) : Action := fun k s =>
  (r.action p f k s).map fun out =>
    if Machine.marked p k then {out with next := out.next.map Observation.remarked} else out

variable {p : Schema.Program} {f : Func} {a b : Action} {n : Nat}
    {code : Block} {r : Route} {events : List Event}

theorem recorded (ok : collect p f a b n code = some events) :
    scanWith (route p f a) n code (Static.begin f) = some ⟨none,[]⟩ ∧
    scanWith (route p f b) n code (Static.begin f) = some ⟨none,[]⟩ ∧
    ∃ xs ys, (trace p f a n 0 code (Static.begin f)).run = some (⟨none,[]⟩,xs) ∧
      (trace p f b n 0 code (Static.begin f)).run = some (⟨none,[]⟩,ys) ∧
      events.map Prod.fst = xs.map key ∧ xs.map key = ys.map key ∧
      Observation.history p f [] (xs.map exitRow) (ys.map exitRow) = some (events.map Prod.snd) := by
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Bool.and_eq_true,
    Option.isNone_iff_eq_none,List.isEmpty_iff,Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨x,xs⟩,u,one,_,⟨nx,ex⟩,⟨y,ys⟩,v,two,_,⟨ny,ey⟩,_,ids,w,data,rfl⟩ := ok
  change x = none at nx
  change xs = [] at ex
  change y = none at ny
  change ys = [] at ey
  subst x xs y ys
  have len : (u.map key).length = w.length := by
    simpa only [List.length_map] using (Observation.size data).1.symm
  refine ⟨?_,?_,u,v,one,two,?_,ids,?_⟩
  · rw [← projected p f a n 0]
    simp only [project,erase,one,Option.map_some]
  · rw [← projected p f b n 0]
    simp only [project,erase,two,Option.map_some]
  · exact List.map_fst_zip (Nat.le_of_eq len)
  · rw [List.map_snd_zip (Nat.le_of_eq len.symm)]
    exact data

theorem original (ok : collect p f (r.action p f) (marked p f r) n code = some events) :
    r.block p f code (Static.begin f) = some ⟨none,[]⟩ ∧
      scanWith (Observation.observe p f r) n code (Static.begin f) = some ⟨none,[]⟩ := by
  exact ⟨Interprocedural.scanned (p := p) (f := f) (route := r) (n := n) code (recorded ok).1,(recorded ok).2.1⟩

theorem service (ok : collect p f (Service.externals p f false) (Service.externals p f true) n code =
      some events) : ∀ flag : Bool,
    scanWith (Service.via p f flag) n code (Static.begin f) = some ⟨none,[]⟩ := by
  intro flag
  cases flag
  · exact (recorded ok).1
  exact (recorded ok).2.1

#print axioms recorded
#print axioms original
#print axioms service
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
