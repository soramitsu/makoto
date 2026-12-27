import RawStep

/-! A structural upper bound on the additional frames needed by
    a block. Visit both arms, every loop head and body, every
    switch case and the actual bodies of callees. -/
namespace Makoto.S1.Raw.Ceiling
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {d n i : Nat} {a : Advice}
  {s : Config C} {b : Budget}

def scan (p : Schema.Program) : Nat → Nat → Block → Bool
  | 0,_,_ => false
  | n+1,d,xs => xs.all fun stmt =>
    match stmt.kind with
    | .Call _ (.Fn i) _ _ | .WithLock _ _ i _ =>
      match p.fns[i]?.bind (·.body) with
      | none => true
      | some ys => decide (0 < d) && scan p n (d-1) ys
    | .If _ yes no => scan p n d yes && scan p n d no
    | .While head _ _ _ body _ => scan p n d head && scan p n d body
    | .Switch _ arms => arms.all fun arm => scan p n d arm.body
    | _ => true

def fits (p : Schema.Program) (d : Nat) (xs : Block) := ∃ n, scan p n d xs = true

def allowed (p : Schema.Program) (d : Nat) : Op → Prop
  | .fault why => why ≠ .depth
  | .call _ _ _ code => 0 < d ∧ fits p (d-1) code
  | .enter code => fits p d code
  | .loop l => fits p d l.head ∧ fits p d l.body
  | _ => True

theorem call {lock : Bool}
    (ok : (match p.fns[i]?.bind (·.body) with
      | none => true
      | some ys => decide (0 < d) && scan p n (d-1) ys) = true) :
    allowed p d (invoke p a i lock) := by
  unfold invoke
  split
  · simp [allowed]
  cases idx : p.fns[i]? with
  | none => simp [allowed]
  | some g =>
    dsimp only
    cases code : g.body with
    | none => dsimp only; split <;> trivial
    | some ys =>
      simp only [idx,Option.bind_some,code,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨ok.1,n,ok.2⟩

theorem first {stmt : Stmt} {tail : Block} (ok : fits p d (stmt :: tail)) (a : Advice) :
    allowed p d (plan p a stmt) ∧ fits p d tail := by
  obtain ⟨n,proof⟩ := ok
  cases n with
  | zero => contradiction
  | succ n =>
    rw [scan,List.all_cons,Bool.and_eq_true] at proof
    refine ⟨?_,n+1,by rw [scan]; exact proof.2⟩
    have head := proof.1
    cases h : stmt.kind <;> simp only [h,plan] at head ⊢
    case Call _ callee _ _ => cases callee; exact call head
    case WithLock => exact call head
    case If =>
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp head
      split
      · simp [allowed]
      · split
        · exact ⟨n,yes⟩
        · exact ⟨n,no⟩
    case While =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp head
      exact ⟨⟨n,x⟩,n,y⟩
    case Switch =>
      split
      · simp [allowed]
      split
      · rename_i arm idx
        exact ⟨n,List.all_eq_true.mp head arm (List.mem_of_getElem? idx)⟩
      · simp [allowed]
    all_goals (try simp only [atom]) <;> (repeat' split) <;> simp [allowed]

def safe (cur : Cursor C) (p : Schema.Program) (d : Nat) : Cont C → Prop
  | .block x => fits p d (cur.rest x)
  | .loop l .. => fits p d l.head ∧ fits p d l.body

def spine (cur : Cursor C) (p : Schema.Program) (d : Nat) (xs : Spine C) :=
  ∀ k ∈ xs, safe cur p d k

theorem jump {xs ys : Spine C} {leave : Bool} (ok : spine cur p d xs)
    (done : unwind leave i xs = .ok ys) : spine cur p d ys := by
  obtain ⟨pre,l,phase,flag,tail,rfl,_,_,rfl⟩ := target done
  have rest : spine cur p d tail :=
    fun k mem => ok k (List.mem_append_right _ (List.mem_cons_of_mem _ mem))
  split
  · exact rest
  · intro k inside
    rcases List.mem_cons.mp inside with rfl | here
    · exact ok (.loop l phase flag) (List.mem_append_right pre List.mem_cons_self)
    · exact rest _ here

def saved (cur : Cursor C) (p : Schema.Program) (depth : Nat) : List (Frame C) → Prop
  | [] => True
  | x :: xs => spine cur p (depth - (xs.length+1)) x.stack ∧ saved cur p depth xs

def valid (cur : Cursor C) (p : Schema.Program) (depth : Nat) (s : Config C) :=
  s.saved.length < depth ∧ spine cur p (depth - (s.saved.length+1)) s.live.stack ∧
  saved cur p depth s.saved

theorem initial {f : Func} {code : Block} (depth : 0 < b.depth) (idx : p.fns[i]? = some f)
    (body : f.body = some code) (scanOK : scan p n (b.depth-1) code = true)
    (start : beginAt cur p i = some s) : valid cur p b.depth s := by
  simp only [beginAt,idx,body,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at start
  cases start
  refine ⟨depth,?_,trivial⟩
  intro k mem
  have hk : k = .block (cur.start code) := List.mem_singleton.mp mem
  subst k
  simp only [safe,cur.init]
  exact ⟨n,scanOK⟩

#print axioms initial
#print axioms jump
end Makoto.S1.Raw.Ceiling
