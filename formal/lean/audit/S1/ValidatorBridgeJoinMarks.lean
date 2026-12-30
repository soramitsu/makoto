import ValidatorBridgeJoinEntry

/-! Init.merge keeps the first entry at a place. Static.merge keeps
    the first occurrence of each place and Boolean pair. These give
    exactly the same ordered output for inputs without contradictory
    marks at any one place. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def consistent (xs : List Hole) : Bool :=
  xs.all fun h => !h.2 || !xs.contains (h.1,false)

def mark (a b : Init) (h : Hole) : Hole :=
  (h.1,h.2 && a.holes.contains (h.1,true) && b.holes.contains (h.1,true))

def kept (a b : Init) (xs : List Hole) :=
  (xs.filter fun h => live a b h.1).map (mark a b)

variable {a b : Init} {q : Place} {xs pre : List Hole}

theorem distinct (ok : consistent xs = true) (yes : (q,true) ∈ xs) : (q,false) ∉ xs := by
  simpa using (List.all_eq_true.mp ok _ yes)

private theorem off (left : consistent a.holes = true) (right : consistent b.holes = true)
    (bad : (q,false) ∈ a.holes ++ b.holes) :
    mark a b (q,true) = mark a b (q,false) := by
  rcases List.mem_append.mp bad with here | there
  · have h : (q,true) ∉ a.holes := fun mem => distinct left mem here
    simp [mark,h]
  have h : (q,true) ∉ b.holes := fun mem => distinct right mem there
  simp [mark,h]

theorem same (left : consistent a.holes = true) (right : consistent b.holes = true)
    {x y : Hole} (first : x ∈ a.holes ++ b.holes) (second : y ∈ a.holes ++ b.holes)
    (eq : x.1 = y.1) : mark a b x = mark a b y := by
  obtain ⟨q,s⟩ := x
  obtain ⟨r,t⟩ := y
  change q = r at eq
  subst r
  cases s <;> cases t
  · rfl
  · exact (off left right first).symm
  · exact off left right second
  rfl

private theorem step (left : consistent a.holes = true) (right : consistent b.holes = true)
    {x : Hole} (sub : pre ⊆ a.holes ++ b.holes) (inside : x ∈ a.holes ++ b.holes) :
    add a b (kept a b pre).eraseDups x = (kept a b (pre ++ [x])).eraseDups := by
  have hit : ((kept a b pre).eraseDups.any fun e => e.1 == x.1) =
      (kept a b pre).contains (mark a b x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_eraseDups,beq_iff_eq,List.contains_iff_mem]
    constructor
    · rintro ⟨e,mem,eq⟩
      obtain ⟨y,inPre,rfl⟩ := List.mem_map.mp mem
      have h := same left right (sub (List.mem_filter.mp inPre).1) inside eq
      rw [← h]
      exact List.mem_map_of_mem inPre
    exact fun h => ⟨_,h,rfl⟩
  rw [add,hit]
  have append : kept a b (pre ++ [x]) =
      kept a b pre ++ if live a b x.1 then [mark a b x] else [] := by
    cases h : live a b x.1 <;> simp [kept,h]
  rw [append,List.eraseDups_append]
  cases alive : live a b x.1
  · simp
  by_cases mem : mark a b x ∈ kept a b pre
  · simp [List.removeAll,mem]
  simp [List.removeAll,mem]
  obtain ⟨q,k⟩ := x
  cases k <;> simp [mark,List.eraseDups_cons]

private theorem walk (left : consistent a.holes = true) (right : consistent b.holes = true)
    (sub : pre ++ xs ⊆ a.holes ++ b.holes) :
    xs.foldl (add a b) (kept a b pre).eraseDups = (kept a b (pre ++ xs)).eraseDups := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,step left right (fun _ h => sub (List.mem_append_left _ h))
      (sub (List.mem_append_right _ (.head _))),ih]
    · simp
    simpa using sub

theorem holes (left : consistent a.holes = true) (right : consistent b.holes = true) :
    (a.merge b).holes = (kept a b (a.holes ++ b.holes)).eraseDups := by
  simpa [Init.merge,kept] using walk (pre := []) (xs := a.holes ++ b.holes) left right
    (by simp)

#print axioms same
#print axioms holes
end Makoto.S1.ValidatorBridge.Flow.Joins
