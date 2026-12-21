import ForestRunSchedule

/-! Provenance follows the selected calls backwards. A copied cell can
refer to another root at another index, including an earlier write. The
source of a box payload records the exact successful oracle draw. -/
namespace Makoto.S1.Forest

inductive Source where
  | cell (root index : Nat)
  | box (cursor : Nat)
  deriving DecidableEq

def Source.get (a : Roots) (x : Int) : Source → Option Value
  | .cell r j => (a r)[j]?
  | .box _ => some (.num .u8 x)

def previous (g : Call) (k cursor : Nat) : Source → Source
  | .cell r j =>
    if r = g.a.root ∧ j = k+g.a.lo then .cell g.b.root (k+g.b.lo)
    else if r = g.c.root ∧ j = k+g.c.lo then .box cursor else .cell r j
  | .box c => .box c

def trace (oracle : Heap.Oracle) : Attempts → Nat → Source → Source
  | [],_,v => v
  | (k,g)::more,cursor,v =>
    let u := trace oracle more (cursor+1) v
    if oracle cursor then previous g k cursor u else u

def written (oracle : Heap.Oracle) (r j : Nat) : Attempts → Nat → Prop
  | [],_ => False
  | (k,g)::more,cursor =>
    (oracle cursor = true ∧
      ((r = g.a.root ∧ j = k+g.a.lo) ∨ (r = g.c.root ∧ j = k+g.c.lo))) ∨
      written oracle r j more (cursor+1)

def Within (ns : List Nat) (xs : Attempts) :=
  ∀ u ∈ xs, u.2.Bounded ns.length ∧ u.2.Fits ns u.1

variable {ns : List Nat} {a : Roots} {g : Call} {xs : Attempts}
  {i j k r cursor : Nat} {x : Int} {oracle : Heap.Oracle} {q : Shape}

theorem Code.within {c : Code} (bounded : c.Bounded ns.length) (fit : c.Fits ns k) :
    Within ns (c.attempts k) := by
  induction c with
  | done => simp [Within,attempts]
  | call g more ih =>
    rw [Bounded] at bounded
    rw [Fits] at fit
    intro u mem
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨bounded.1,fit.1⟩
    exact ih bounded.2 fit.2 u tail
  | branch l y z more hy hz hm =>
    rw [Bounded] at bounded
    rw [Fits] at fit
    intro u mem
    rw [attempts] at mem
    rcases List.mem_append.mp mem with arm | tail
    · split at arm <;> rename_i take
      · exact hy bounded.2.1 (by simpa only [if_pos take] using fit.1) u arm
      exact hz bounded.2.2.1 (by simpa only [if_neg take] using fit.1) u arm
    exact hm bounded.2.2.2 fit.2 u tail

theorem Code.countdown_within {c : Code} (bounded : c.Bounded ns.length)
    (fit : ∀ k < i, c.Fits ns k) : Within ns (c.countdown i) := by
  induction i with
  | zero => simp [Within,countdown]
  | succ k ih =>
    intro u mem
    rw [countdown] at mem
    rcases List.mem_append.mp mem with first | later
    · exact within bounded (fit k (by omega)) u first
    exact ih (fun j lt => fit j (by omega)) u later

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe) (pre : i ≤ q.form.limit) :
    Within q.sizes (q.schedule i) := by
  obtain ⟨ok,fit⟩ := safe
  have ord := bounded.2.2.2.2
  unfold schedule
  cases f : q.form <;> rw [f] at pre fit ok <;> simp only [Form.limit,Form.count,Form.Ok] at pre fit ok
  · exact Code.within ord (fit i (by omega))
  · exact Code.countdown_within ord (fun k lt => fit k (by omega))
  · exact Code.countdown_within ord (fun k lt => fit k (by omega))

theorem trace_off (off : ¬ written oracle r j xs cursor) :
    trace oracle xs cursor (.cell r j) = .cell r j := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons p more ih =>
    obtain ⟨k,g⟩ := p
    rw [written,not_or] at off
    rw [trace,ih off.2]
    by_cases success : oracle cursor = true
    · rw [if_pos success,previous,if_neg (fun h => off.1 ⟨success,.inl h⟩),
        if_neg (fun h => off.1 ⟨success,.inr h⟩)]
    rw [if_neg success]

private theorem in_bounds {b : Arg} (ord : b.Bounded ns.length) (fit : b.Fits ns k)
    (len : ∀ i, i < ns.length → (a i).length = size ns i) :
    k+b.lo < (a b.root).length := by
  rw [len _ ord.1]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left fit.1 _) fit.2

theorem previous_get (cursor : Nat) (v : Source) (ord : g.Bounded ns.length)
    (fit : g.Fits ns k) (len : ∀ i, i < ns.length → (a i).length = size ns i) :
    v.get (g.changed k x a) x = (previous g k cursor v).get a x := by
  cases v with
  | box c => rfl
  | cell r j =>
    have ac := ord.2.2.2.2.1
    by_cases left : r = g.a.root
    · subst r
      simp only [Source.get,Call.changed,if_true,previous,ac,true_and,false_and,if_false]
      by_cases same : j = k+g.a.lo
      · subst j
        rw [if_pos rfl,List.getElem?_set_self (in_bounds ord.1 fit.1 len)]
        change some ((a g.b.root)[k+g.b.lo]?.getD .unit) = (a g.b.root)[k+g.b.lo]?
        rw [List.getElem?_eq_getElem (in_bounds ord.2.1 fit.2.1 len)]
        rfl
      rw [if_neg same,List.getElem?_set_ne (Ne.symm same)]
    by_cases right : r = g.c.root
    · subst r
      simp only [Source.get,Call.changed,if_true,previous,left,true_and,false_and,if_false]
      by_cases same : j = k+g.c.lo
      · subst j
        rw [if_pos rfl,List.getElem?_set_self (in_bounds ord.2.2.1 fit.2.2 len)]
      rw [if_neg same,List.getElem?_set_ne (Ne.symm same)]
    simp [Source.get,Call.changed,previous,left,right]

theorem trace_get (within : Within ns xs)
    (len : ∀ i, i < ns.length → (a i).length = size ns i) (v : Source) :
    v.get (effect oracle x xs cursor a) x = (trace oracle xs cursor v).get a x := by
  induction xs generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := within _ List.mem_cons_self
    have tail : Within ns more := fun u m => within _ (List.mem_cons_of_mem _ m)
    rw [effect,trace]
    by_cases success : oracle cursor = true
    · rw [if_pos success,if_pos success]
      have keep (r : Nat) (lt : r < ns.length) : (g.changed k x a r).length = size ns r := by
        unfold Call.changed
        split
        · exact List.length_set.trans (len r lt)
        split
        · exact List.length_set.trans (len r lt)
        exact len r lt
      exact (ih tail keep).trans (previous_get cursor _ first.1 first.2 len)
    rw [if_neg success,if_neg success]
    exact ih tail len

theorem trace_box {draw : Nat} (src : trace oracle xs cursor (.cell r j) = .box draw) :
    cursor ≤ draw ∧ draw < cursor+xs.length ∧ oracle draw = true := by
  induction xs generalizing cursor draw with
  | nil => contradiction
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    rw [trace] at src
    rw [List.length_cons]
    cases prev : trace oracle more (cursor+1) (.cell r j) with
    | box d =>
      have ⟨lo,hi,yes⟩ := ih prev
      have eq : d = draw := by simpa [prev,previous] using src
      exact ⟨by omega,by omega,eq ▸ yes⟩
    | cell u p =>
      simp only [prev,previous] at src
      split at src <;> try contradiction
      rename_i yes
      split at src <;> try contradiction
      split at src <;> try contradiction
      cases src
      exact ⟨by omega,by omega,yes⟩

theorem trace_cell {u p : Nat} (within : Within ns xs) (root : r < ns.length)
    (index : j < size ns r) (src : trace oracle xs cursor (.cell r j) = .cell u p) :
    u < ns.length ∧ p < size ns u := by
  induction xs generalizing cursor u p with
  | nil =>
    cases src
    exact ⟨root,index⟩
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := within _ List.mem_cons_self
    have tail : Within ns more := fun u m => within _ (List.mem_cons_of_mem _ m)
    rw [trace] at src
    split at src
    · cases prev : trace oracle more (cursor+1) (.cell r j) with
      | box d =>
        rw [prev] at src
        contradiction
      | cell r' j' =>
        rw [prev,previous] at src
        split at src
        · cases src
          have b := first.2.2.1
          exact ⟨first.1.2.1.1,Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.1 _) b.2⟩
        split at src
        · contradiction
        cases src
        exact ih tail prev
    exact ih tail src

-- Every dynamic destination is present in the corresponding static
-- write set, even when the selected arm switches between iterations.
private def Unchanged (r : Nat) (xs : Attempts) :=
  ∀ u ∈ xs, r ≠ u.2.a.root ∧ r ≠ u.2.c.root

private theorem attempted {c : Code} (off : c.writes r = false) :
    Unchanged r (c.attempts k) := by
  induction c with
  | done => simp [Unchanged,Code.attempts]
  | call g more ih =>
    simp only [Code.writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at off
    intro u mem
    rw [Code.attempts] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Ne.symm off.1.1,Ne.symm off.1.2⟩
    exact ih off.2 u tail
  | branch l y z more hy hz hm =>
    simp only [Code.writes,Bool.or_eq_false_iff] at off
    intro u mem
    rw [Code.attempts] at mem
    rcases List.mem_append.mp mem with arm | tail
    · split at arm
      · exact hy off.1.1 u arm
      exact hz off.1.2 u arm
    exact hm off.2 u tail

private theorem unmodified {c : Code} (off : c.writes r = false) :
    Unchanged r (c.countdown i) := by
  induction i with
  | zero => simp [Unchanged,Code.countdown]
  | succ k ih =>
    intro u mem
    rw [Code.countdown] at mem
    rcases List.mem_append.mp mem with first | later
    · exact attempted off u first
    exact ih u later

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ cuts q.sizes.length q.code) :
    effect oracle x (q.schedule i) cursor a r = a r := by
  have free : q.code.writes r = false := by
    cases h : q.code.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  have keep : Unchanged r (q.schedule i) := by
    unfold schedule
    cases q.form with
    | straight => exact attempted free
    | loop | recur => exact unmodified free
  generalize q.schedule i = ys at *
  induction ys generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := keep _ List.mem_cons_self
    have tail : Unchanged r more := fun u m => keep u (List.mem_cons_of_mem _ m)
    rw [effect,ih tail]
    split
    · rw [Call.changed,if_neg first.1,if_neg first.2]
    rfl

end Makoto.S1.Forest
