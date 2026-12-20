import NestLogic
import NestSufficient

/-! Derive all slice conditions at each point by extending the same
prefix valuation through both checked reads and a successful allocation
at the selected site. Unreached inner levels add no requirements. -/
namespace Makoto.S1.Nest
open Projection
open Multi (envOf full fills_append)
open Forest (Cursor)

variable {q : Shape} {s : Scope} {u k : Nat} {ds : List Layer} {b : Bool}
  {c : Cursor} {g : Grid.Call}

theorem probe_arm (bound : q.Bounded) (reach : Reach q s k u)
    (fit : q.ExtraFits k u) (guardOk : Valid (s.guardRows q))
    (ord : g.Bounded q.sizes.length) (roots : c.root = s.root) (base : c.base = s.base+7+q.extraBinders)
    (good : Valid (g.rows c q.sizes.length s.last s.sum (s.armVars q) (s.arm q b))) :
    q.left.Fits q.sizes k u ∧ q.right.Fits q.sizes k u ∧ g.Fits q.sizes k u := by
  obtain ⟨xs,width,real⟩ := reach (q.color b) (q.color_byte b)
  let prefix₀ := xs ++ guardCells q b k u
  let ρ := envOf (prefix₀ ++ g.probe k u)
  obtain ⟨first,calls⟩ := fills_append.mp (full (prefix₀ ++ g.probe k u))
  rw [Nat.zero_add,show prefix₀.length = c.base by
    rw [List.length_append,width,guard_width,← Nat.add_assoc,base]] at calls
  rw [fills_append,Nat.zero_add,width] at first
  have a := real (Chain.pick ρ c.base) first.1
  obtain ⟨left,right,arm⟩ := arm_model bound fit a guardOk first.2
  exact ⟨left,right,Grid.Call.rows_necessary ord good arm a.pt a.x
    (by rw [roots]; exact a.current.lengths) calls⟩

theorem Reach.leaf (bound : q.Bounded) (reach : Reach q s k u) (valid : Valid (s.leaf q)) :
    q.Fits k u := by
  have rows := ArrayCall.valid_append.mp valid
  have arms := ArrayCall.valid_append.mp rows.2
  have extra := Reach.extra bound reach rows.1
  have ord := bound.2.2.2.2.2.2.2.2
  have yes := probe_arm (c := s.firstCursor q) (g := q.yes) (b := true)
    bound reach extra rows.1 ord.1 rfl rfl arms.1
  have no := probe_arm (c := s.otherCursor q) (g := q.no) (b := false)
    bound reach extra rows.1 ord.2.1 rfl rfl arms.2
  exact ⟨yes.1,yes.2.1,yes.2.2,no.2.2,extra⟩

theorem Reach.steps (bound : q.Bounded) (caps : ∀ d ∈ ds, d.cap < 2^64)
    (reach : Reach q s k u) (valid : Valid (Scope.steps q s ds)) : q.Accept u k ds := by
  induction ds generalizing s k u with
  | nil =>
    rw [Shape.Accept]
    exact Reach.leaf bound reach valid
  | cons d ds ih =>
    rw [Scope.steps,ArrayCall.valid_append] at valid
    have ok := control_ok valid.1
    rw [Shape.Accept]
    refine ⟨reach.entry bound ok,?_⟩
    intro n lt
    obtain ⟨small,next⟩ := reach.advance bound ok (caps d List.mem_cons_self) lt
    exact ⟨small,ih (fun _ m => caps _ (List.mem_cons_of_mem d m)) next valid.2⟩

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.core) : q.Safe :=
  Reach.steps bound bound.2.2.2.2.1 (first_reach bound) (ArrayCall.valid_append.mp valid).2

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.core ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.Nest
