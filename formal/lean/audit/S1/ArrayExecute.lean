import ArraySteps
import Instructions

/-! Run the decoded caller prefix on Core frames. Each fresh usize slot
implements the corresponding symbolic binder. The original byte array and
the scalar parameters remain available throughout the checked prefix. -/
namespace Makoto.S1.ArrayCall
open Projection

variable {ρ : Env} {s : Frame} {c : Context} {j i d n k : Nat} {b : Step} {bs : List Step}

def Step.localStmt : Step → Local
  | .range d l h _ => .range ⟨0,[]⟩ (.copy l) (.copy h) d (d+1)
  | .index d i _ => .bounds d (.copy i) ⟨0,[]⟩
  | .add d i k _ => .bind d (.binary .add (.copy i) (.const (.num .usize k)))
  | .sub d i k _ => .bind d (.binary .sub (.copy i) (.const (.num .usize k)))

def run : Nat → Frame → List Step → Option Frame
  | _,s,[] => some s
  | j,s,b :: bs => do
    let t ← (execute ⟨6,j⟩ s b.localStmt).toOption
    run (j+1) t bs

def Shape.owns (q : Shape) : Nat → Bool
  | 0 => false
  | i+1 => q.inputs[i]?.any fun x => x.2 == .box

def Shape.byte (q : Shape) (i : Nat) (x : Int) :=
  if q.owns i then Value.box (.num .u8 x) else .num .u8 x

variable {q : Shape}

def Models (q : Shape) (ρ : Env) (s : Frame) (c : Context) : Prop :=
  s 0 = some (.array ((ρ.lists 0).map (Value.num .u8))) ∧
  (∀ i, word 64 (.iv i) ∈ c.facts → s i = some (.num .usize (ρ.ints i))) ∧
  (∀ i, word 8 (.iv i) ∈ c.facts → s i = some (q.byte i (ρ.ints i)))

def Shape.initial (q : Shape) (ρ : Env) : Frame
  | 0 => some (.array ((ρ.lists 0).map (Value.num .u8)))
  | i+1 => (q.inputs[i]?).map fun (_,a) =>
      match a with
      | .size => .num .usize (ρ.ints (i+1))
      | .byte => .num .u8 (ρ.ints (i+1))
      | .box => .box (.num .u8 (ρ.ints (i+1)))

theorem Shape.initial_models (q : Shape) (ρ : Env) : Models q ρ (q.initial ρ) q.start := by
  refine ⟨rfl,?_,?_⟩
  all_goals
    intro i mem
    simp only [start,List.mem_append,List.mem_singleton] at mem
    rcases mem with (bad | input) | req
    · simp [arrayWF,word] at bad
    · obtain ⟨⟨⟨name,ty⟩,j⟩,seen,eq⟩ := List.mem_map.mp input
      have found := List.mk_mem_zipIdx_iff_getElem?.mp seen
      cases ty <;> simp [word] at eq <;> simp [initial,← eq,found,byte,owns]
    · obtain ⟨test,_,eq⟩ := List.mem_map.mp req
      cases h : test.strict <;> simp [Cond.test,h,word] at eq

def Step.updated (ρ : Env) (s : Frame) : Step → Frame
  | .range d l h _ =>
    setSlot (setSlot s d (some (.num .usize (ρ.ints l)))) (d+1) (some (.num .usize (ρ.ints h)))
  | .index d i _ => setSlot s d (some (.num .usize (ρ.ints i)))
  | .add d i k _ => setSlot s d (some (.num .usize (ρ.ints i + k)))
  | .sub d i k _ => setSlot s d (some (.num .usize (ρ.ints i - k)))

private theorem scoped_word (scope : ∀ e ∈ c.facts, e.scoped c.vars false = true)
    (mem : word n (.iv i) ∈ c.facts) : i < c.vars.length := by
  have h := scope _ mem
  apply Classical.byContradiction
  intro bad
  simp [word,E.scoped,List.getElem?_eq_none (Nat.le_of_not_lt bad)] at h

private theorem previous (fresh : b.fresh c = true) (bound : i < c.vars.length) :
    b.updated ρ s i = s i := by
  cases b <;> simp [Step.fresh,Step.updated,setSlot] at * <;> grind

private theorem written (mem : word 64 (.iv i) ∈ b.more) :
    b.updated ρ s i = some (.num .usize ((b.run ρ).ints i)) := by
  cases b <;> simp [Step.more,bindNum,word] at mem <;>
    simp [Step.updated,Step.run,assign,setSlot] <;> grind

private theorem no_byte (b : Step) : word 8 (.iv i) ∉ b.more := by
  cases b <;> simp [Step.more,bindNum,word]

theorem Models.next (models : Models q ρ s c)
    (scope : ∀ e ∈ c.facts, e.scoped c.vars false = true) (fresh : b.fresh c = true) :
    Models q (b.run ρ) (b.updated ρ s) (c.next b) := by
  have agree := Step.preserves (ρ := ρ) fresh
  have pos : 0 < c.vars.length := by
    cases b <;> simp [Step.fresh] at fresh <;> omega
  refine ⟨?_,?_,?_⟩
  · rw [previous fresh pos,models.1,← agree.1]
  · intro i mem
    rcases List.mem_append.mp mem with old | new
    · have bound := scoped_word scope old
      rw [previous fresh bound,models.2.1 i old,← agree.2.2.2.2 i bound]
    · exact written new
  · intro i mem
    rcases List.mem_append.mp mem with old | new
    · have bound := scoped_word scope old
      rw [previous fresh bound,models.2.2 i old,← agree.2.2.2.2 i bound]
    · exact False.elim (no_byte b new)


private theorem size_copy {x : Int} (slot : s i = some (.num .usize x)) :
    operand s (.copy i) = some (.num .usize x,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

private theorem size_const (s : Frame) (small : k < 2^64) :
    operand s (.const (.num .usize k)) = some (.num .usize k,s) := by
  have fits : Ty.usize.Fits k := by
    change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
    omega
  simp [operand,Value.num,Value.literal,fits]

private theorem view_bytes (models : Models q ρ s c) :
    readView s ⟨0,[]⟩ = some ⟨.array ((ρ.lists 0).map (Value.num .u8)),some⟩ := by
  have allowed (xs : List Int) : allowedAll .read (xs.map (Value.num .u8)) = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [allowedAll,Value.num,Value.allowed,ih]
  simp [readView,view,models.1,descend,Value.allowed,allowed]

private theorem bind_scalar {r : Except Fault Scalar} {x : Scalar} (ok : r = .ok x) :
    (do
      let (v,t) ← (do let y ← r
                      return (Value.scalar y,s))
      return setSlot t d (some v)) = Except.ok (setSlot s d (some (.scalar x))) := by
  rw [ok]
  rfl

private theorem add_ok {x : Int} (slot : s i = some (.num .usize x)) (small : k < 2^64)
    (fits : Ty.usize.Fits (x + ↑k)) :
    execute ⟨6,j⟩ s (.bind d (.binary .add (.copy i) (.const (.num .usize k)))) =
      .ok (setSlot s d (some (.num .usize (x + ↑k)))) := by
  simp only [execute,eval,size_copy slot,size_const s small,Bind.bind,Except.bind,need]
  have done : checked ⟨6,j⟩ .usize (x + ↑k) = .ok (.num .usize (x + ↑k)) := if_pos fits
  exact bind_scalar done

private theorem sub_ok {x : Int} (slot : s i = some (.num .usize x)) (small : k < 2^64)
    (fits : Ty.usize.Fits (x - ↑k)) :
    execute ⟨6,j⟩ s (.bind d (.binary .sub (.copy i) (.const (.num .usize k)))) =
      .ok (setSlot s d (some (.num .usize (x - ↑k)))) := by
  simp only [execute,eval,size_copy slot,size_const s small,Bind.bind,Except.bind,need]
  have done : checked ⟨6,j⟩ .usize (x - ↑k) = .ok (.num .usize (x - ↑k)) := if_pos fits
  exact bind_scalar done

def Step.small (step : Step) : Bool :=
  match step with
  | .add _ _ n _ | .sub _ _ n _ => decide (n < 2^64)
  | _ => true

theorem step_ok (fresh : b.fresh c = true) (facts : Holds ρ c.facts)
    (valid : Valid (b.goals c j)) (small : b.small = true) (models : Models q ρ s c) :
    execute ⟨6,j⟩ s b.localStmt = .ok (b.updated ρ s) := by
  have low (a : Nat) (mem : word 64 (.iv a) ∈ c.facts) : 0 ≤ ρ.ints a :=
    ((word_iff _ _ _).mp (facts _ mem)).1
  cases b with
  | range d l h t =>
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    obtain ⟨⟨⟨⟨_,_⟩,_⟩,ml⟩,mh⟩ := fresh
    have start := low _ ml
    have order : ρ.ints l ≤ ρ.ints h := (valid_cons.mp valid).1 ρ facts
    have stop : ρ.ints h ≤ (ρ.lists 0).length :=
      (valid_cons.mp (valid_cons.mp valid).2).1 ρ facts
    simp only [Step.localStmt,Step.updated,execute,size_copy (models.2.1 _ ml),
      size_copy (models.2.1 _ mh),Bind.bind,Except.bind,need,Value.num,view_bytes models,
      Value.elems,List.length_map]
    rw [if_neg (by simp),if_neg (by omega)]
    rfl
  | index d i t =>
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    have start := low _ fresh.2
    have stop : ρ.ints i < (ρ.lists 0).length := (valid_cons.mp valid).1 ρ facts
    simp only [Step.localStmt,Step.updated,execute,size_copy (models.2.1 _ fresh.2),
      Bind.bind,Except.bind,need,Value.num,view_bytes models,Value.elems,List.length_map]
    rw [if_neg (by omega)]
    rfl
  | add d i k t =>
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    exact add_ok (models.2.1 i fresh.2) (of_decide_eq_true small)
      ((word_iff _ _ _).mp ((valid_cons.mp valid).1 ρ facts))
  | sub d i k t =>
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    exact sub_ok (models.2.1 i fresh.2) (of_decide_eq_true small)
      ((word_iff _ _ _).mp ((valid_cons.mp valid).1 ρ facts))


theorem executed (order : ordered c bs = true) (facts : Holds ρ c.facts)
    (valid : Valid (checks c j bs))
    (small : bs.all (fun step => match step with
      | .add _ _ n _ | .sub _ _ n _ => decide (n < 2^64)
      | _ => true) = true)
    (models : Models q ρ s c) :
    ∃ t, run j s bs = some t ∧ Models q (bs.foldl Step.run ρ) t (bs.foldl Context.next c) := by
  induction bs generalizing ρ s c j with
  | nil => exact ⟨s,rfl,models⟩
  | cons b bs ih =>
    simp only [ordered,Bool.and_eq_true,List.all_eq_true] at order
    obtain ⟨⟨scope,fresh⟩,rest⟩ := order
    obtain ⟨now,later⟩ := valid_append.mp valid
    rw [List.all_cons,Bool.and_eq_true] at small
    have h : b.small = true := by cases b <;> exact small.1
    have step := step_ok fresh facts now h models
    have first : ordered c [b] = true := by
      simp only [ordered,Bool.and_eq_true,List.all_eq_true]
      exact ⟨⟨scope,fresh⟩,trivial⟩
    have check : Valid (checks c j [b]) := valid_append.mpr ⟨now,valid_nil⟩
    have next : Holds (b.run ρ) (c.next b).facts := (run_steps first facts check).2
    obtain ⟨t,done,model⟩ := ih rest next later small.2 (models.next scope fresh)
    exact ⟨t,by rw [run,step]; exact done,model⟩

end Makoto.S1.ArrayCall
