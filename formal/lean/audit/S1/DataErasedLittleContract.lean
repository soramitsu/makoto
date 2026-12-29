import DataErasedLittleFinish

/-! Recognize the exact precondition, result equation, little-endian
    read and frame formula for the arbitrary starting offset. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
attribute [local instance] words

private def token (i : Nat) := Term.var (.free i .MathInt)
private def env : Env :=
  ⟨[some (token 0),some (token 1),some (token 2)],
    [some (token 3),some (token 4),some (token 5)],some (token 6),[]⟩

private def assign (v : View) : Valuation
  | .free 0 _ => v.cur 0
  | .free 1 _ => v.cur 1
  | .free 2 _ => v.cur 2
  | .free 3 _ => v.old 0
  | .free 4 _ => v.old 1
  | .free 5 _ => v.old 2
  | .free 6 _ => v.result
  | _ => .unit

def matchesAll (p : Program) (cs : List Clause) (ts : List Term) :=
  decide (cs.map (fun c => render p env true c.prop) = ts.map some)

def needs (k : Nat) := [room (token 0) (token 1) k]

def promises (k : Nat) :=
  [(token 6).eq (plus (token 1) k),(le0 (token 0) (token 1) (token 6)).eq (token 2),
    wrote (token 3) (token 0) (token 1) (token 6)]

def params : List Param := [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩]

def parameters : List Param → Bool
  | [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] => true
  | _ => false

theorem exactParams {ps : List Param} (ok : parameters ps = true) : ps = params := by
  unfold parameters at ok
  split at ok
  · rfl
  · contradiction

def bound (p : Program) (f : Func) (k : Nat) (ty : IntTy) :=
  decide (parameters f.params = true ∧ f.ret = .Int .Usize ∧ f.mayDiverge = false ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Int .Usize) ∧ (f.locals[2]?).map LocalDecl.ty = some (.Int ty)) &&
    matchesAll p f.requires (needs k) && matchesAll p f.ensures (promises k)

variable {p : Program} {f : Func} {v : View} {cs : List Clause} {ts : List Term}
    {k : Nat} {ty : IntTy} {args : List Value} {s : Store} {out : Value}

private theorem shown : Shows p (assign v) env v := by
  constructor
  · intro l t ok
    match l with
    | 0 | 1 | 2 | _+3 => simp [env] at ok <;> subst t <;> rfl
  · intro l t ok
    match l with
    | 0 | 1 | 2 | _+3 => simp [env] at ok <;> subst t <;> rfl
  · intro t ok; simp [env] at ok; subst t; rfl
  · simp [env]

theorem recognized (ok : matchesAll p cs ts = true) :
    (∀ c ∈ cs, (mean p v c.prop).yes) ↔ ∀ t ∈ ts, t.holds p (assign v) := by
  have same := of_decide_eq_true ok
  constructor
  · intro all t mem
    have got := List.mem_map_of_mem (f := some) mem
    rw [← same] at got
    obtain ⟨c,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (assign v) ↔ _ := renders c.prop shown eq
    exact right.mpr (all c inside)
  · intro all c mem
    have got := List.mem_map_of_mem (f := fun d : Clause => render p env true d.prop) mem
    rw [same] at got
    obtain ⟨t,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (assign v) ↔ _ := renders c.prop shown eq.symm
    exact right.mp (all t inside)

theorem requires (ok : bound p f k ty = true) (size : Within p f args)
    (space : (inputs args 1).num + k ≤ (inputs args 0).children.length) :
    Requires p f args := by
  simp only [bound,Bool.and_eq_true] at ok
  refine ⟨size,(recognized ok.1.2).mpr ?_⟩
  intro t mem
  cases List.mem_singleton.mp mem
  exact space

def Written (k : Nat) (args : List Value) (s : Store) (out : Value) : Prop :=
  let a := (inputs args 1).num
  let now := (image (slot s 0)).children
  image out = .int (a+k) ∧
  Image.int (value now a (a+k) 0) = inputs args 2 ∧
  Wrote (inputs args 0).children now a (a+k)

theorem written (ok : bound p f k ty = true) (post : Promises p f args s out) :
    Written k args s out := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_⟩,_⟩,ok⟩ := ok
  have decl := exactParams decl
  have proof := (recognized ok).mp post
  simp [promises,plus,add,token,le0,readInt,numeric,wroteHolds,assign,finals,exclusive,
    decl,params] at proof
  obtain ⟨eq,data,frame⟩ := proof
  rw [eq,Image.numInt] at data frame
  exact ⟨eq,data,frame⟩

theorem promised (ok : bound p f k ty = true) (given : Written k args s out) :
    Promises p f args s out := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_⟩,_⟩,ok⟩ := ok
  have decl := exactParams decl
  obtain ⟨eq,data,frame⟩ := given
  apply (recognized ok).mpr
  simp [promises,plus,add,token,le0,readInt,numeric,wroteHolds,assign,finals,exclusive,
    decl,params,eq]
  exact ⟨data,frame⟩

#print axioms promised
#print axioms recognized
#print axioms written
end Makoto.S1.Raw.Full.Goal.Erased.Little
