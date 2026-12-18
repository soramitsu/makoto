import Instructions
import Generator

/- Checked u32 blocks with arbitrary input arity, an arbitrary sequence
of immutable temporaries, and a mathematical result equation. The raw
variable index is the position in the binder list. Each instruction
introduces exactly one new version, after checking its operands. -/
namespace Makoto.S1.Straight

inductive Op where
  | add | sub | mul
  deriving DecidableEq

def Op.apply (o : Op) (a b : Int) : Int :=
  match o with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

def Op.instruction : Op → Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul

abbrev Env := Nat → Int

inductive Expr where
  | var (i : Nat)
  | int (n : Int)
  | arith (op : Op) (a b : Expr)
  deriving DecidableEq

def Expr.width : Expr → Nat
  | .var i => i+1
  | .int _ => 0
  | .arith _ a b => max a.width b.width

def Expr.val (ρ : Env) : Expr → Int
  | .var i => ρ i
  | .int n => n
  | .arith op a b => op.apply (a.val ρ) (b.val ρ)

inductive Fact where
  | le (a b : Expr)
  | eq (a b : Expr)
  | both (a b : Fact)
  | neg (f : Fact)
  deriving DecidableEq

def Fact.width : Fact → Nat
  | .le a b | .eq a b => max a.width b.width
  | .both a b => max a.width b.width
  | .neg f => f.width

def Fact.holds (ρ : Env) : Fact → Prop
  | .le a b => a.val ρ ≤ b.val ρ
  | .eq a b => a.val ρ = b.val ρ
  | .both a b => a.holds ρ ∧ b.holds ρ
  | .neg f => ¬ f.holds ρ

def within (x : Expr) : Fact := .both (.le (.int 0) x) (.le x (.int 4294967295))
def Holds (hs : List Fact) (ρ : Env) := ∀ h ∈ hs, h.holds ρ

structure Goal where
  id : String
  kind : String
  binders : List String
  hyps : List Fact
  claim : Fact
  deriving DecidableEq

def Valid (gs : List Goal) := ∀ g ∈ gs, ∀ ρ, Holds g.hyps ρ → g.claim.holds ρ

structure Step where
  site : Nat
  name : String
  op : Op
  left : Nat
  right : Nat

structure Body where
  name : String
  args : List String
  requires : List Fact
  steps : List Step
  lastSite : Nat
  result : Nat
  expected : Expr

def Body.initial (f : Body) :=
  (List.range f.args.length).map (fun i => within (.var i)) ++ f.requires

def inScope (n : Nat) (xs : List Step) (r : Nat) : Bool :=
  match xs with
  | [] => r < n
  | s :: ss => s.left < n && s.right < n && inScope (n+1) ss r

def Body.scoped (f : Body) : Bool :=
  f.initial.all (fun h => h.width ≤ f.args.length) && f.expected.width ≤ f.args.length &&
    inScope f.args.length f.steps f.result

def Step.expr (s : Step) : Expr := .arith s.op (.var s.left) (.var s.right)

def Step.action (s : Step) (n : Nat) : Local :=
  .bind n (.binary s.op.instruction (.copy s.left) (.copy s.right))

def ident (f : Body) (site : Nat) (kind : String) :=
  f.name ++ "#s" ++ toString site ++ "." ++ kind ++ ".1"

def extend (hs : List Fact) (n : Nat) (s : Step) :=
  hs ++ [Fact.eq (.var n) s.expr, within (.var n)]

def generate (f : Body) (bs : List String) (hs : List Fact) : List Step → List Goal
  | [] => [⟨ident f f.lastSite "postcondition", "postcondition", bs, hs,
            .eq (.var f.result) f.expected⟩]
  | s :: ss =>
    ⟨ident f s.site "overflow", "overflow", bs, hs, within s.expr⟩ ::
      generate f (bs ++ [s.name]) (extend hs bs.length s) ss

def Body.goals (f : Body) := generate f f.args f.initial f.steps

def code (f : Body) (id n : Nat) : List Step → Code Frame Value
  | [] => returnSlot ⟨id,f.lastSite⟩ f.result
  | s :: ss => .seq (instruction ⟨id,s.site⟩ (s.action n)) (code f id (n+1) ss)

def frame (n : Nat) (ρ : Env) : Frame := fun i =>
  if i < n then some (.num .u32 (ρ i)) else none

def Body.function (f : Body) (id : Nat) : Function Frame Value where
  body := code f id f.args.length f.steps
  pre t := ∃ ρ, t = frame f.args.length ρ ∧ Holds f.initial ρ
  post t _ v := ∀ ρ, t = frame f.args.length ρ → v = .num .u32 (f.expected.val ρ)
  total := true

variable {n : Nat} {ρ σ : Env}

def Agree (n : Nat) (ρ σ : Env) := ∀ i, i < n → ρ i = σ i

theorem Expr.stable (e : Expr) (size : e.width ≤ n) (same : Agree n ρ σ) :
    e.val ρ = e.val σ := by
  induction e with
  | var i => exact same i size
  | int k => rfl
  | arith o a b l r =>
    obtain ⟨h,k⟩ := Nat.max_le.mp size
    rw [val,val,l h,r k]

theorem Fact.stable (h : Fact) (size : h.width ≤ n) (same : Agree n ρ σ) :
    h.holds ρ ↔ h.holds σ := by
  induction h with
  | le a b | eq a b =>
    obtain ⟨l,r⟩ := Nat.max_le.mp size
    rw [holds,holds,a.stable l same,b.stable r same]
  | both a b l r =>
    obtain ⟨x,y⟩ := Nat.max_le.mp size
    rw [holds,holds,l x,r y]
  | neg f ih => rw [holds,holds,ih size]

def write (ρ : Env) (n : Nat) (s : Step) : Env :=
  fun i => if i = n then s.expr.val ρ else ρ i

theorem previous (ρ : Env) (n : Nat) (s : Step) : Agree n (write ρ n s) ρ :=
  fun _ lt => if_neg (Nat.ne_of_lt lt)

theorem step (id : Nat) (s : Step) (left : s.left < n) (right : s.right < n)
    (ok : (within s.expr).holds ρ) :
    execute ⟨id,s.site⟩ (frame n ρ) (s.action n) = .ok (frame (n+1) (write ρ n s)) := by
  have read (i : Nat) (lt : i < n) :
      operand (frame n ρ) (.copy i) = some (.num .u32 (ρ i), frame n ρ) := by
    rw [operand,readSlot,show frame n ρ i = _ from if_pos lt]
    rfl
  have eqn : execute ⟨id,s.site⟩ (frame n ρ) (s.action n) = (do
      let (v,t) ← (do
        let w ← checked ⟨id,s.site⟩ .u32 (s.expr.val ρ)
        pure (Value.scalar w,frame n ρ))
      pure (setSlot t n (some v))) := by
    rw [Step.action,execute,eval_binary_copies (read _ left) (read _ right)]
    rcases s with ⟨_,_,o,_,_⟩
    cases o <;> rfl
  rw [eqn,checked,if_pos (show Ty.u32.Fits _ from ok)]
  change Except.ok (setSlot _ _ _) = _
  congr 1
  funext i
  by_cases atSlot : i = n
  · subst i
    simp [setSlot,frame,write,Value.num]
  · have iff : i < n+1 ↔ i < n := by omega
    simp [setSlot,frame,write,atSlot,iff]

def Sized (n : Nat) (hs : List Fact) := ∀ h ∈ hs, h.width ≤ n

theorem advance {hs : List Fact} {s : Step} (sized : Sized n hs)
    (left : s.left < n) (right : s.right < n) (prior : Holds hs ρ)
    (ok : (within s.expr).holds ρ) :
    Sized (n+1) (extend hs n s) ∧ Holds (extend hs n s) (write ρ n s) := by
  have bound : s.expr.width ≤ n := Nat.max_le_of_le_of_le left right
  constructor
  · intro g mem
    simp only [extend,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with old | rfl | rfl
    · exact Nat.le.step (sized g old)
    · exact Nat.max_le_of_le_of_le (Nat.le_refl _) (Nat.le.step bound)
    · simp [within,Fact.width,Expr.width]
  · intro g mem
    simp only [extend,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with old | rfl | rfl
    · exact (g.stable (sized _ old) (previous _ _ _)).mpr (prior _ old)
    · rw [Fact.holds,Expr.val,s.expr.stable bound (previous _ _ _)]
      exact if_pos rfl
    · change 0 ≤ write ρ n s n ∧ write ρ n s n ≤ 4294967295
      rw [show write ρ n s n = _ from if_pos rfl]
      exact ok

theorem block (p : Program Frame Value) (id : Nat) (old : Frame) (f : Body)
    (bs : List String) (hs : List Fact) (steps : List Step) (ρ : Env)
    (inputs : ∀ σ, old = frame f.args.length σ → f.expected.val ρ = f.expected.val σ)
    (live : inScope bs.length steps f.result = true)
    (size : f.expected.width ≤ bs.length) (sized : Sized bs.length hs)
    (haveFacts : Holds hs ρ) (checkedGoals : Valid (generate f bs hs steps)) :
    wp p (id,old) (code f id bs.length steps) (returns (f.function id) old) (frame bs.length ρ) := by
  induction steps generalizing bs hs ρ with
  | nil =>
    have lt : f.result < bs.length := of_decide_eq_true live
    rw [generate] at checkedGoals
    have out : ρ f.result = f.expected.val ρ := checkedGoals _ List.mem_cons_self ρ haveFacts
    have slot : readSlot (frame bs.length ρ) f.result = some (.num .u32 (ρ f.result)) := by
      rw [readSlot,show frame bs.length ρ f.result = _ from if_pos lt]
      rfl
    rw [code,returnSlot,wp,slot]
    refine ⟨fun _ => ?_, by simp⟩
    rw [wp,returns]
    intro σ h
    rw [slot]
    change Value.num .u32 (ρ f.result) = _
    rw [out,inputs σ h]
  | cons s ss ih =>
    rw [inScope,Bool.and_eq_true,Bool.and_eq_true] at live
    obtain ⟨⟨l,r⟩,next⟩ := live
    have left := of_decide_eq_true l
    have right := of_decide_eq_true r
    rw [generate] at checkedGoals
    have ok : (within s.expr).holds ρ := checkedGoals _ List.mem_cons_self ρ haveFacts
    obtain ⟨larger,facts⟩ := advance sized left right haveFacts ok
    rw [code,wp,wp_instruction]
    refine ⟨_,step id s left right ok,?_⟩
    rw [thenPost]
    have len : (bs ++ [s.name]).length = bs.length+1 := by simp
    have rest := ih (bs ++ [s.name]) (extend hs bs.length s) (write ρ bs.length s)
      (fun σ eq => (f.expected.stable size (previous _ _ _)).trans (inputs σ eq))
      (by rw [len]; exact next) (by rw [len]; exact Nat.le.step size)
      (by rw [len]; exact larger) facts
      (fun g mem => checkedGoals g (List.mem_cons_of_mem _ mem))
    rw [len] at rest
    exact rest

theorem establishes (p : Program Frame Value) (id : Nat) (f : Body)
    (scope : f.scoped = true) (checkedGoals : Valid f.goals)
    (old : Frame) (pre : (f.function id).pre old) :
    wp p (id,old) (f.function id).body (returns (f.function id) old) old := by
  obtain ⟨ρ,rfl,haveFacts⟩ := pre
  rw [Body.scoped,Bool.and_eq_true,Bool.and_eq_true] at scope
  obtain ⟨⟨hs,size⟩,live⟩ := scope
  have bound := of_decide_eq_true size
  refine block _ _ _ _ f.args f.initial f.steps ρ ?_ live bound ?_ haveFacts checkedGoals
  · intro σ eq
    apply f.expected.stable bound
    intro i hi
    have same := congrFun eq i
    simpa [frame,hi,Value.num] using same
  · exact fun h mem => of_decide_eq_true (List.all_eq_true.mp hs h mem)

end Makoto.S1.Straight
