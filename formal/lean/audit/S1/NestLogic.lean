import NestProbe

/-! A short-circuit comparison has two binder layouts. In RHS goals
the untaken arm is absent. At the join both arms contribute binders
and only the selected arm contributes hypotheses. -/
namespace Makoto.S1.Nest
open Projection
open Multi (Cell Fills fills_append fills_cons full bit)

variable {q : Shape} {e : Extra} {s : Scope} {ρ : Env} {b : Bool} {k u r : Nat}

theorem extra_ok (bound : q.Bounded) (h : q.extra = some e) :
    e.left.Bounded q.sizes.length ∧ e.right.Bounded q.sizes.length ∧
    e.left.root ≠ e.right.root ∧ e.left.root ≠ q.left.root ∧ e.left.root ≠ q.right.root ∧
    e.right.root ≠ q.left.root ∧ e.right.root ≠ q.right.root := by
  have ok := bound.2.2.2.2.2.2.2.2.2.2.2
  rwa [Shape.ExtraOK,h] at ok

def rhsCells (e : Extra) (f : Color) (b : Bool) (k u : Nat) :=
  e.left.cells f k u ++ e.right.cells f k u ++ [bit b]

theorem Reach.extra (bound : q.Bounded) (reach : Reach q s k u) (valid : Valid (s.guardRows q)) :
    q.ExtraFits k u := by
  unfold Shape.ExtraFits
  cases hit : q.extra with
  | none => trivial
  | some e =>
    obtain ⟨l,r,_⟩ := extra_ok bound hit
    obtain ⟨primary,extra⟩ := ArrayCall.valid_append.mp valid
    rw [Scope.moreRows,hit] at extra
    obtain ⟨one,two⟩ := ArrayCall.valid_append.mp extra
    obtain ⟨xs,width,model⟩ := reach (q.color false) (q.color_byte false)
    obtain ⟨⟨base,first⟩,right⟩ := (fills_append.trans
      (and_congr_left fun _ => fills_append)).mp
        (full (xs ++ firstCells q false k u ++ rhsCells e (q.color false) false k u))
    rw [Nat.zero_add,width] at first
    rw [Nat.zero_add,List.length_append,width,show (firstCells q false k u).length = 7 from rfl] at right
    have fixed := model _ base
    obtain ⟨_,_,facts,flag⟩ := first_model bound fixed primary first
    rw [Shape.firstBit,hit] at flag
    have pre : Holds _ (s.rhsPrefix q e) :=
      holds_append.mpr ⟨facts,holds_cons.mpr ⟨flag,holds_nil _⟩⟩
    simp only [rhsCells,fills_append] at right
    obtain ⟨fit,ok,_⟩ := Load.realize l fixed (q.color_byte false) one pre right.1.1
    have second := Load.realize r fixed (q.color_byte false) two
      (holds_append.mpr ⟨pre,ok⟩) right.1.2
    exact ⟨fit,second.1⟩

theorem rhs_model (bound : q.Bounded) (hit : q.extra = some e) (fit : q.ExtraFits k u)
    (a : Fixed q s k u (q.color b) ρ) (h : Fills ρ r (rhsCells e (q.color b) b k u)) :
    Holds ρ (s.rhsFacts e r) ∧ ρ.flags (r+6) = b := by
  obtain ⟨l,m,diff,la,lb,ra,rb⟩ := extra_ok bound hit
  rw [Shape.ExtraFits,hit] at fit
  simp only [rhsCells,fills_append] at h
  obtain ⟨x,first⟩ := Load.rebind l a (q.color_byte b) fit.1 bound.1 h.1.1
  obtain ⟨y,second⟩ := Load.rebind m a (q.color_byte b) fit.2 bound.1 h.1.2
  have flag : ρ.flags (r+6) = b := (fills_cons.mp h.2).1.2.1
  have cmp : (compareFact e.gt r).eval ρ 0 := by
    apply compare_ok diff _ _ flag
    · simpa [Shape.color,hit,la,lb] using first
    · simpa [Shape.color,hit,ra,rb] using second
  exact ⟨holds_append.mpr ⟨holds_append.mpr ⟨x,y⟩,holds_cons.mpr ⟨cmp,holds_nil _⟩⟩,flag⟩

def joinCells (e : Extra) (f : Color) (b : Bool) (k u : Nat) : List Cell :=
  if e.either then [bit true] ++ rhsCells e f b k u ++ [bit b,bit b]
  else rhsCells e f b k u ++ [bit b,bit false,bit b]

theorem join_model (bound : q.Bounded) (hit : q.extra = some e) (fit : q.ExtraFits k u)
    (a : Fixed q s k u (q.color b) ρ) (flag : ρ.flags (s.base+6) = q.firstBit b)
    (h : Fills ρ (s.base+7) (joinCells e (q.color b) b k u)) :
    Holds ρ (s.shortFacts e) ∧ ρ.flags (s.base+6+10) = b := by
  rw [Shape.firstBit,hit] at flag
  cases logic : e.either
  · simp only [joinCells,logic,Bool.false_eq_true,if_false,fills_append] at h
    obtain ⟨rhs,out⟩ := rhs_model bound hit fit a h.1
    have tail : Fills ρ (s.base+14) [bit b,bit false,bit b] := h.2
    simp only [fills_cons,Cell.read,bit] at tail
    obtain ⟨⟨_,copy,_⟩,_,⟨_,last,_⟩,_⟩ := tail
    refine ⟨?_,last⟩
    simp only [Scope.shortFacts,logic,Bool.false_eq_true,if_false,holds_append,Chain.edges_iff,
      Forest.guarded_iff]
    simp [holds_cons,holds_nil,Cross.test,E.eval,flag,logic,rhs,copy,last,out]
  · simp only [joinCells,logic,if_true,fills_append] at h
    obtain ⟨rhs,out⟩ := rhs_model bound hit fit a h.1.2
    have tail : Fills ρ (s.base+15) [bit b,bit b] := h.2
    simp only [fills_cons,Cell.read,bit] at tail
    obtain ⟨⟨_,copy,_⟩,⟨_,last,_⟩,_⟩ := tail
    refine ⟨?_,last⟩
    change Holds ρ (s.rhsFacts e (s.base+7+1)) at rhs
    change ρ.flags (s.base+7+7) = b at out
    simp only [Scope.shortFacts,logic,if_true,holds_append,Chain.edges_iff,Forest.guarded_iff]
    simp [holds_cons,holds_nil,Cross.test,E.eval,flag,logic,rhs,copy,last,out]

def guardCells (q : Shape) (b : Bool) (k u : Nat) :=
  firstCells q b k u ++ match q.extra with
    | none => []
    | some e => joinCells e (q.color b) b k u

theorem guard_width :
    (guardCells q b k u).length = 7 + q.extraBinders := by
  cases hit : q.extra with
  | none => simp [guardCells,firstCells,Load.cells,Shape.extraBinders,hit]
  | some e =>
    cases op : e.either <;>
      simp [guardCells,firstCells,Load.cells,Shape.extraBinders,joinCells,rhsCells,op,hit]

theorem arm_model (bound : q.Bounded) (fit : q.ExtraFits k u)
    (fixed : Fixed q s k u (q.color b) ρ) (valid : Valid (s.guardRows q))
    (h : Fills ρ s.base (guardCells q b k u)) :
    q.left.Fits q.sizes k u ∧ q.right.Fits q.sizes k u ∧ Holds ρ (s.arm q b) := by
  rw [guardCells,fills_append,show (firstCells q b k u).length = 7 from rfl] at h
  obtain ⟨l,r,ok,flag⟩ := first_model bound fixed (ArrayCall.valid_append.mp valid).1 h.1
  refine ⟨l,r,holds_append.mpr ⟨holds_append.mpr ⟨ok,?_⟩,holds_cons.mpr ⟨?_,holds_nil _⟩⟩⟩
  · cases eq : q.extra with
    | none => exact holds_nil _
    | some e =>
      rw [eq] at h
      exact (join_model bound eq fit fixed flag h.2).1
  change ρ.flags (s.base+6+q.extraBinders) = b
  cases eq : q.extra with
  | none => simpa [Shape.firstBit,Shape.extraBinders,eq] using flag
  | some e =>
    rw [eq] at h
    rw [Shape.extraBinders,eq]
    exact (join_model bound eq fit fixed flag h.2).2

end Makoto.S1.Nest
