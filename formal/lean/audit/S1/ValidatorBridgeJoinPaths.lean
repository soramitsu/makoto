import ValidatorBridgeJoinMarks

/-! Record the path lengths supporting dynamic index checks.
    On accepted inputs, projecting the merged validator frame gives
    exactly the static checker's next state, including hole order. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Entry

def supportedAt (s : Static.St) : Bool :=
  s.index.all (supported (record s).state.lengths)

def admissible (s : Static.St) : Bool := consistent s.holes && supportedAt s

variable {x y z : Static.St} {xs : List Static.St}

theorem merged (left : admissible x = true) (right : admissible y = true) :
    ((record x).merge (record y)).view = Static.merge x y := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp right
  have h := holes (a := (record x).state) (b := (record y).state) a c
  have i : ((record x).merge (record y)).view.index = x.index.filter y.index.contains := by
    apply List.filter_eq_self.mpr
    intro entry mem
    obtain ⟨l,r⟩ := List.mem_filter.mp mem
    exact (supports _).mpr ⟨List.all_eq_true.mp b _ l,
      List.all_eq_true.mp d _ (List.contains_iff_mem.mp r)⟩
  let build := fun holes index =>
    Static.St.mk (List.zipWith (· && ·) x.whole y.whole) (List.zipWith (· || ·) x.maybe y.maybe)
      holes (x.facts.filter y.facts.contains) index
  exact (congrArg (fun hs => build hs _) h).trans (congrArg (build _) i)

def pair (x y : Static.St) : Option Static.St := do
  guard (admissible x && admissible y)
  return ((record x).merge (record y)).view

theorem pairEq (ok : pair x y = some z) : Static.merge x y = z := by
  simp only [pair,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨a,b⟩,out⟩ := ok
  exact (merged a b).symm.trans out

theorem folded (ok : xs.foldlM pair x = some y) : xs.foldl Static.merge x = y := by
  induction xs generalizing x with
  | nil => exact Option.some.inj ok
  | cons s ss ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨z,pick,rest⟩ := ok
    rw [List.foldl_cons,pairEq pick]
    exact ih rest

def gather : List Static.St → Option (Option Static.St)
  | [] => some none
  | u::us => (us.foldlM pair u).map some

theorem gathered {r : Option Static.St} (ok : gather xs = some r) : Static.meet xs = r := by
  cases xs with
  | nil => exact Option.some.inj ok
  | cons u us =>
    obtain ⟨_,fold,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact congrArg some (folded fold)

#print axioms merged
#print axioms pairEq
#print axioms gathered
end Makoto.S1.ValidatorBridge.Flow.Joins
