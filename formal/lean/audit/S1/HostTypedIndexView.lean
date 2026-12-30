import HostTypedIndexFacts

/-! Relate numerical variables to a view. Mutable slice lengths may
    cross a snapshot boundary only with an explicit preservation proof. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}

abbrev Names := Nat → Option Expr

def emptyNames : Names := fun _ => none

def assign (σ : Names) (i : Nat) (t : Expr) : Names :=
  fun j => if j = i then some t else σ j

def length (p : Schema.Program) (f : Func) (i : Nat) :=
  !exclusive f i || (f.locals[i]?).any (fun d => Static.sliced p d.ty)

structure Context (p : Schema.Program) (f : Func) (post : Bool) (σ : Names)
    (q : Quantities) (v : View) : Prop where
  localNow : ∀ i, exclusive f i = false → (v.cur i).num = q.argument i
  localOld : ∀ i, exclusive f i = false → (v.old i).num = q.argument i
  sizeNow : ∀ i, length p f i = true → ((v.cur i).children.length : Int) = q.size i
  sizeOld : ∀ i, length p f i = true → ((v.old i).children.length : Int) = q.size i
  result : post = true → v.result.num = q.result
  extent : post = true → (v.result.children.length : Int) = q.sizeOut
  typed : post = true → Rep p f.ret v.result
  bound : ∀ i t, σ i = some t → (v.bound i).num = val q t

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

theorem snapshot (ok : Context p f post σ q v) :
    Context p f post σ q {v with cur := v.old} :=
  ⟨ok.localOld,ok.localOld,ok.sizeOld,ok.sizeOld,ok.result,ok.extent,ok.typed,ok.bound⟩

theorem bind (ok : Context p f post σ q v) {d : Image}
    (hit : d.num = val q t) :
    Context p f post (assign σ i t) q (v.bind i d) := by
  refine ⟨ok.localNow,ok.localOld,ok.sizeNow,ok.sizeOld,ok.result,ok.extent,ok.typed,?_⟩
  intro j u read
  by_cases same : j = i
  · simp only [assign,same,if_true,Option.some.injEq] at read
    subst u
    simpa only [View.bind,same,if_true] using hit
  simp only [assign,View.bind,if_neg same] at read ⊢
  exact ok.bound _ _ read

def changed (q : Quantities) (i : Nat) (n : Int) :=
  {q with slot := fun j => if j = i then n else q.slot j}

theorem quantify (ok : Context p f post σ q v) (i : Nat) (n : Int) :
    Context p f post (assign emptyNames i (.var i)) (changed q i n) (v.bind i (.int n)) := by
  have fresh : Context p f post emptyNames (changed q i n) v :=
    ⟨ok.localNow,ok.localOld,ok.sizeNow,ok.sizeOld,ok.result,ok.extent,ok.typed,
      fun _ _ h => by contradiction⟩
  exact bind fresh (by simp only [Image.numInt,val,changed,if_true])

def extent (p : Schema.Program) (r : Table) (f : Func) (post : Bool) : Spec → Option Expr
  | ⟨.View ⟨.Local i,_,_⟩,_,_⟩ =>
    if length p f i then some (.len i) else none
  | ⟨.View ⟨.Old ⟨.Local i,_,_⟩,_,_⟩,_,_⟩ =>
    if length p f i then some (.len i) else none
  | ⟨.View ⟨.Result,_,_⟩,_,_⟩ => if post then some .extent else none
  | ⟨.Call i xs,.Seq .MathInt,_⟩ =>
    if r = .acyclic ∧ call p r i xs (.Seq .MathInt) = true then some (.lit 2) else none
  | _ => none

theorem measured (defs : accepts p r = true) (ok : Context p f post σ q v)
    (hit : extent p r f post e = some t) :
    ((@mean (interpretation p r) p v e).children.length : Int) = val q t := by
  letI : Meaning := interpretation p r
  unfold extent at hit
  split at hit <;> try contradiction
  all_goals
    split at hit <;> try contradiction
    cases hit
    rename_i yes
  · rw [mean,mean]
    exact ok.sizeNow _ yes
  · rw [mean,mean,mean]
    exact ok.sizeOld _ yes
  · rw [mean,mean]
    exact ok.extent yes
  rename_i idxName args place
  obtain ⟨rfl,used⟩ := yes
  obtain ⟨g,idx,_,_,_,_,shape⟩ := declared used
  rw [mean,if_neg (show ¬isBool p (.Seq .MathInt) = true from by intro z; contradiction)]
  have law : Follows p (interpretation p .acyclic) :=
    meaningFollows (Bool.and_eq_true_iff.mp defs).1
  rw [(law _ _ _ idx).1]
  obtain ⟨xs,eq,len⟩ := pairProduced (m:=interpretation p .acyclic) (p:=p)
    (view:=View.given g (@means (interpretation p .acyclic) p v args)) shape
  rw [eq]
  simp only [row,Image.children,List.length_map,len,val]
  rfl

#print axioms measured
#print axioms quantify
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
