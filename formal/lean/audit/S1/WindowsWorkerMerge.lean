import WindowsWorkerApart

/-! Insert a worker's own operations at any positions among the
    other lock events. The counter only advances, so no new launch
    can collide with the worker, even after its row disappears. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Split
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} {s t : Registry V} {k : Nat} {xs : List (Change V)}
  {u v : Slot V}

theorem merge (child : 1 < k) (old : k < s.next)
    (other : Interleaving s (xs.flatMap (apart k)) t)
    (own : Run u (xs.flatMap (actions k)) v)
    (safe : ∀ a e, (a,e) ∈ xs.flatMap (actions k) → a ≠ .reserve k) :
    Interleaving (s.put k u) xs (t.put k v) := by
  induction xs generalizing s u with
  | nil =>
    cases other
    cases own
    exact .nil _
  | cons c xs ih =>
    cases c with
    | fail =>
      cases other with
      | cons move tail =>
        cases move
        exact .cons .fail (ih old tail own safe)
    | skip =>
      cases other with
      | cons move tail =>
        cases move with
        | skip room => exact .cons (.skip room) (ih (Nat.lt_succ_of_lt old) tail own safe)
    | spawn j =>
      cases other with
      | cons move tail =>
        cases move with
        | spawn _ room =>
          have rest := ih (Nat.lt_succ_of_lt old) tail own safe
          rw [commute old] at rest
          exact .cons (.spawn j room) rest
    | update i a e =>
      by_cases same : i = k
      · subst i
        simp only [List.flatMap_cons,apart,actions,if_true,List.nil_append,List.cons_append]
          at other own safe
        cases own with
        | @cons _ _ w _ _ _ go rest =>
          have allowed := safe a e List.mem_cons_self
          have first : step ((s.put k u).read k) a = some (w,e) := by
            simpa [Tasks.Table.put] using go
          refine .cons (.update child allowed first) ?_
          rw [overwrite]
          exact ih old other rest fun b f h => safe b f (List.mem_cons_of_mem _ h)
      · simp only [List.flatMap_cons,apart,actions,if_neg same,if_neg (Ne.symm same),
          List.nil_append,List.cons_append] at other own safe
        cases other with
        | cons move tail =>
          cases move with
          | @update _ _ w _ pos allowed go =>
            have first : step ((s.put k u).read i) a = some (w,e) := by
              simpa [Tasks.Table.put,same] using go
            have rest := ih (s := s.put i w) old tail own safe
            rw [exchange s same] at rest
            exact .cons (.update pos allowed first) rest

#print axioms merge
end Makoto.S1.Cooperative.Lifecycle.Windows.Split
