import EffectValueRows

/- A control stack for the translated execution programs. The machine takes
   one action, branch, loop test or back edge at a time. In particular it
   does not build a list of iterations, unfold a loop on a fault or call
   the source program evaluator in its transition function. -/
namespace NiuePay.IntegratedMachine
open EffectProgram
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Op where
  | execute (p : Stmt)
  | test (id : Nat) (asc : Bool) (cur stop : Int) (body : Stmt) (back : List Expr)
  | carry (id : Nat) (back : List Expr)

abbrev Config (T : Type) := List Op × Result T

def within (asc : Bool) (i b : Int) : Bool := if asc then i ≤ b else b ≤ i
def next (asc : Bool) (i : Int) : Int := if asc then i + 1 else i - 1

variable {A B S T : Type}

def advance (m : Model B T) (k : List Op) (s : T) : Op → Config T
  | .execute .skip => (k,.normal,s)
  | .execute (.action f xs) => (k,m.send f (values m s xs) s)
  | .execute (.seq p q) => (.execute p :: .execute q :: k,.normal,s)
  | .execute (.cond e l r) =>
    (.execute (if m.truth (eval m s e) then l else r) :: k,.normal,s)
  | .execute (.loop id asc lo hi init body back) =>
    (.test id asc (m.number (eval m s lo)) (m.number (eval m s hi)) body back :: k,
      .normal,m.cells id (values m s init) s)
  | .test id asc i stop body back =>
    if within asc i stop then
      (.execute body :: .carry id back :: .test id asc (next asc i) stop body back :: k,
       .normal,m.index id i s)
    else (k,.normal,m.close id s)
  | .carry id back => (k,.normal,m.cells id (values m s back) s)

def step (m : Model B T) : Config T → Config T
  | ([],r) => ([],r)
  | (x::k,.normal,s) => advance m k s x
  | (_::k,.raised,s) => (k,.raised,s)
  | (_::k,.abort,s) => (k,.abort,s)

inductive Steps (m : Model B T) : Config T → Config T → Prop where
  | refl (q) : Steps m q q
  | take {q r} : Steps m (step m q) r → Steps m q r

variable {m : Model B T}

theorem transitive {q r t : Config T} (h : Steps m q r) (g : Steps m r t) : Steps m q t := by
  induction h with
  | refl => exact g
  | take _ ih => exact .take (ih g)

theorem resumeSteps {q : Config T} {r : Result T} (h : Steps m q ([],r)) :
    Steps m (step m q) ([],r) := by
  cases h with
  | refl => exact .refl _
  | take g => exact g

theorem unique {q : Config T} {r t : Result T}
    (h : Steps m q ([],r)) (g : Steps m q ([],t)) : r = t := by
  suffices ∀ y, Steps m q y → ∀ v, y = ([],v) → Steps m q ([],t) → v = t from
    this _ h _ rfl g
  clear h g
  intro y a
  induction a with
  | refl =>
    rintro v rfl u
    generalize eq : ([],v) = x at u
    generalize endEq : ([],t) = z at u
    induction u with
    | refl => exact (Prod.mk.inj (eq.trans endEq.symm)).2
    | take _ ih => exact ih (by rw [← eq]; rfl) endEq
  | take _ ih =>
    intro v e u
    exact ih v e (resumeSteps u)

theorem unfoldIndices (a : Bool) (i b : Int) :
    indices a i b = if within a i b then i :: indices a (next a i) b else [] := by
  cases a
  · by_cases h : b ≤ i
    · have e : (i-b+1).toNat = ((i-1)-b+1).toNat+1 := by omega
      simp only [indices,within,next,Bool.false_eq_true,if_false,decide_eq_true_eq,h,if_true]
      rw [e,List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro n _
        simp only [Function.comp_apply]
        omega
    · have e : (i-b+1).toNat = 0 := by omega
      simp [indices,within,h,e]
  · by_cases h : i ≤ b
    · have e : (b-i+1).toNat = (b-(i+1)+1).toNat+1 := by omega
      simp only [indices,within,next,if_true,decide_eq_true_eq,h]
      rw [e,List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro n _
        simp only [Function.comp_apply]
        omega
    · have e : (b-i+1).toNat = 0 := by omega
      simp [indices,within,h,e]


def Completes (m : Model B T) (p : Stmt) : Prop :=
  ∀ (k : List Op) (s : T), Steps m (.execute p :: k,.normal,s) (k,run m p s)

def cycle (m : Model B T) (id : Nat) (p : Stmt) (back : List Expr)
    (r : Result T) (i : Int) : Result T :=
  resume r fun s => resume (run m p (m.index id i s)) fun t =>
    (.normal,m.cells id (values m t back) t)

theorem halted (id : Nat) (p : Stmt) (back : List Expr) (xs : List Int)
    (r : Result T) (h : r.1 ≠ .normal) : xs.foldl (cycle m id p back) r = r := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons]
    have stop : cycle m id p back r i = r := by simp [cycle,resume,h]
    rwa [stop]

theorem loop (id : Nat) (p : Stmt) (back : List Expr) (a : Bool) (b : Int)
    (body : Completes m p) (k : List Op) (xs : List Int) (i : Int)
    (ok : indices a i b = xs) (s : T) :
    Steps m (.test id a i b p back :: k,.normal,s)
      (k,resume (xs.foldl (cycle m id p back) (.normal,s)) (fun t => (.normal,m.close id t))) := by
  induction xs generalizing i s with
  | nil =>
    rw [unfoldIndices] at ok
    split at ok
    · contradiction
    · rename_i h
      apply Steps.take
      simp only [step,advance,if_neg h]
      exact .refl _
  | cons j xs ih =>
    rw [unfoldIndices] at ok
    split at ok
    · rename_i h
      obtain ⟨rfl,tail⟩ := List.cons.inj ok
      apply Steps.take
      simp only [step,advance,h,if_true,List.foldl_cons]
      apply transitive (body _ _)
      simp only [cycle,resume,beq_iff_eq,if_true]
      cases eq : run m p (m.index id i s) with
      | mk tag t =>
        cases tag with
        | normal =>
          apply Steps.take
          simpa [resume,step,advance] using ih _ tail (m.cells id (values m t back) t)
        | raised =>
          have stop := halted (m:=m) id p back xs (.raised,t) (by simp)
          simp only [reduceCtorEq,if_false,stop]
          exact .take (.take (.refl _))
        | abort =>
          have stop := halted (m:=m) id p back xs (.abort,t) (by simp)
          simp only [reduceCtorEq,if_false,stop]
          exact .take (.take (.refl _))
    · contradiction

theorem completes (m : Model B T) (p : Stmt) : Completes m p := by
  induction p with
  | skip => exact fun _ _ => .take (.refl _)
  | action => exact fun _ _ => .take (.refl _)
  | seq x y ih jh =>
    intro k s
    apply Steps.take
    simp only [step,advance,run]
    apply transitive (ih _ _)
    cases run m x s with
    | mk tag t =>
      cases tag with
      | normal => exact jh _ _
      | raised | abort => exact .take (.refl _)
  | cond e l r ih jh =>
    intro k s
    apply Steps.take
    simp only [step,advance,run]
    split
    · exact ih _ _
    · exact jh _ _
  | loop id a lo hi init p back ih =>
    intro k s
    apply Steps.take
    simp only [step,advance,run]
    exact loop id p back a _ ih k _ _ rfl _

theorem exactRun (m : Model B T) (p : Stmt) (s : T) (r : Result T) :
    Steps m ([.execute p],.normal,s) ([],r) ↔ run m p s = r := by
  have h := completes m p [] s
  exact ⟨fun g => unique h g,fun e => e ▸ h⟩


def observe (st : T → S) (q : Config T) : Config S := (q.1,project st q.2)

variable {src : Model A S} {value : B → A} {st : T → S}

theorem action (law : Models src m value st) (k : List Op) (t : T) (op : Op) :
    observe st (advance m k t op) = advance src k (st t) op := by
  cases op with
  | execute p =>
    cases p with
    | skip | seq => rfl
    | action f xs =>
      exact congrArg (fun r => (k,r)) ((law.send f (values m t xs) t).trans (by rw [vector law]))
    | cond =>
      simp only [advance,law.truth,expression law]
      rfl
    | loop =>
      simp only [advance,observe,project,law.number,expression law,law.cells,vector law]
  | test =>
    simp only [advance]
    split <;> simp only [observe,project,law.index,law.close]
  | carry => simp only [advance,observe,project,law.cells,vector law]

theorem simulate (law : Models src m value st) (q : Config T) :
    observe st (step m q) = step src (observe st q) := by
  obtain ⟨k,tag,t⟩ := q
  cases k with
  | nil => rfl
  | cons x xs =>
    cases tag with
    | normal => exact action law xs t x
    | raised | abort => rfl

def ticks (m : Model B T) (q : Config T) : Nat → Config T
  | 0 => q
  | n+1 => step m (ticks m q n)

theorem trace (law : Models src m value st) (q : Config T) (n : Nat) :
    observe st (ticks m q n) = ticks src (observe st q) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ticks,ticks,simulate law,ih]

theorem corpus (law : Models src m value st) (name : String) (p : Pair)
    (mem : (name,p) ∈ batches.flatten) (t : T) :
    (∀ n, observe st (ticks m ([.execute p.c],.normal,t) n) =
      ticks src ([.execute p.sail],.normal,st t) n) ∧
    (∃ r, Steps m ([.execute p.c],.normal,t) ([],r)) ∧
    ∀ r, Steps m ([.execute p.c],.normal,t) ([],r) →
      project st r = run src p.sail (st t) := by
  have same : p.c = p.sail := List.map_inj_left.mp complete _ mem
  refine ⟨fun n => ?_,⟨_,completes m p.c [] t⟩,fun r h => ?_⟩
  · rw [trace law,same]
    rfl
  · rw [← (exactRun m p.c t r).mp h]
    exact verified law name p mem t

#print axioms transitive
#print axioms resumeSteps
#print axioms unique
#print axioms unfoldIndices
#print axioms halted
#print axioms loop
#print axioms completes
#print axioms exactRun
#print axioms action
#print axioms simulate
#print axioms trace
#print axioms corpus
end NiuePay.IntegratedMachine
