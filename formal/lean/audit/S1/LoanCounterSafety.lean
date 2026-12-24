import LoanCounterTotal

/-! Total correctness of the decoded loop fragment. The local rules range
over every code block and writeback order. They describe one instruction
at a time and never mention fuel, execution of the loop or reachability. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

variable {p : Schema.Program} {o : Schedule} {s : Frame} {i k : Nat}
  {c : Code} {ord : Sequence.Orders} {ops : List Op}

def wp (p : Schema.Program) (ord : Sequence.Orders) :
    List Op → (Frame → Prop) → Frame → Prop
  | [],post,s => post s
  | a::rest,post,s => ∃ t, applyOp p ord s a = some t ∧ wp p ord rest post t

theorem wp_iff (post : Frame → Prop) :
    wp p ord ops post s ↔ ∃ t, block p ord ops s = some t ∧ post t := by
  induction ops generalizing s with
  | nil => simp [wp,block,List.foldlM]
  | cons a rest ih =>
    cases h : applyOp p ord s a <;> simp [wp,block,List.foldlM,h,ih]

abbrev Predicate := Nat → Nat → Frame → Prop

/-- The remaining number of body iterations is an exact variant.
The exit requires an initialized result. -/
def Obligations (p : Schema.Program) (c : Code) (inv : Predicate) (post : Answer → Prop) :=
  ∀ i k s, inv i k s → ∀ order, Sequence.Allowed order →
    wp p order c.head (fun h => match k with
    | 0 => h c.cond = some (.scalar (.flag false)) ∧
        wp p order c.tail (fun t => ∃ r, t c.result = some r ∧ post ⟨r,t,i⟩) h
    | m+1 => h c.cond = some (.scalar (.flag true)) ∧
        wp p order c.body (inv (i+1) m) h) s

inductive Reached (p : Schema.Program) (c : Code) (start : Frame) :
    Nat → Frame → Prop where
  | entry : Reached p c start 0 start
  | next {i s h t ord} : Reached p c start i s → Sequence.Allowed ord →
      block p ord c.head s = some h → h c.cond = some (.scalar (.flag true)) →
      block p ord c.body h = some t → Reached p c start (i+1) t

variable {inv : Predicate} {post : Answer → Prop} {start : Frame} {n : Nat}

theorem invariant_at (valid : Obligations p c inv post) (initial : inv 0 n start)
    (path : Reached p c start i s) : ∃ k, i+k = n ∧ inv i k s := by
  induction path with
  | entry => exact ⟨n,Nat.zero_add n,initial⟩
  | @next i s h t ord _ legal test yes body ih =>
    obtain ⟨k,bound,live⟩ := ih
    obtain ⟨_,actual,cond⟩ := (wp_iff _).mp (valid _ _ _ live ord legal)
    rw [test] at actual
    cases actual
    cases k with
    | zero => simp [yes] at cond
    | succ k =>
      obtain ⟨_,actual,done⟩ := (wp_iff _).mp cond.2
      rw [body] at actual
      cases actual
      exact ⟨k,by omega,done⟩

/-- Each reachable loop head has a unique result for the chosen future
orders. No finite failing computation can have sufficient fuel. -/
theorem total_wp (valid : Obligations p c inv post) (live : inv i k s) (legal : Legal o) :
    ∃ a, post a ∧ a.iterations = i+k ∧
      ∀ fuel, cycle p c o fuel i s = if k < fuel then some a else none := by
  induction k generalizing i s with
  | zero =>
    obtain ⟨h,test,cond,endRule⟩ := (wp_iff _).mp (valid _ _ _ live _ (legal i))
    obtain ⟨t,tail,r,ret,goal⟩ := (wp_iff _).mp endRule
    refine ⟨⟨r,t,i⟩,goal,rfl,?_⟩
    rintro (_|f)
    · rfl
    · simp [cycle,test,cond,tail,ret]
  | succ k ih =>
    obtain ⟨h,test,cond,bodyRule⟩ := (wp_iff _).mp (valid _ _ _ live _ (legal i))
    obtain ⟨t,body,rest⟩ := (wp_iff _).mp bodyRule
    obtain ⟨a,goal,total,exec⟩ := ih rest
    refine ⟨a,goal,by omega,?_⟩
    rintro (_|f)
    · rfl
    · simp [cycle,test,cond,body,exec]

#print axioms wp_iff
#print axioms invariant_at
#print axioms total_wp
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
