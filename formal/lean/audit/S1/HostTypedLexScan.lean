import HostTypedLexGuard

/-! Check every call including nested argument expressions. Only
    conditionals introduce new guards. The original expression checker
    covers subterms using only earlier declarations. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}

def prior (i j : Nat) := decide (j < i)

def inspect (i : Nat) (g : SpecFn) : Nat → Evidence → Spec → Bool
  | 0,_,_ => false
  | n+1,s,e =>
    let visit := inspect i g n
    match e with
    | ⟨.Call j args,_,_⟩ => args.all (visit s) && target i g s j args
    | ⟨.If c a b,_,_⟩ => visit s c && visit (branch s c true) a && visit (branch s c false) b
    | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Some a,_,_⟩
    | ⟨.Field a _,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.Repeat a _,_,_⟩
    | ⟨.Tag a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => visit s a
    | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
    | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ => visit s a && visit s b
    | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ => visit s a && visit s b && visit s c
    | _ => says (prior i) e

def check (p : Schema.Program) (n : Nat) :=
  p.specFns.zipIdx.all fun (g,i) => inspect i g n (fun _ => false) g.body

variable {s : Evidence}

theorem previous (h : Agree p M N i xs) : Same M N (prior i) := by
  intro j yes
  have drop : ∀ ys, Less p (j,ys) (i,xs) := fun _ => .inl (of_decide_eq_true yes)
  exact ⟨funext fun ys => (h j ys (drop ys)).1,funext fun ys => (h j ys (drop ys)).2⟩

theorem args (all : ∀ a ∈ es, @mean M p v a = @mean N p v a) :
    @means M p v es = @means N p v es := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    simp only [means,all e List.mem_cons_self,ih (fun a mem => all a (List.mem_cons_of_mem _ mem))]

theorem same (idx : p.specFns[i]? = some g) (h : Agree p M N i xs)
    (armed : Armed s (.given g xs)) (hit : inspect i g n s e = true) :
    @mean M p (.given g xs) e = @mean N p (.given g xs) e := by
  induction n generalizing e s with
  | zero => contradiction
  | succ n ih =>
    simp only [inspect] at hit
    split at hit
    · rename_i j inputs ty sp
      obtain ⟨inside,to⟩ := Bool.and_eq_true_iff.mp hit
      have agree := args fun a mem => ih armed (List.all_eq_true.mp inside a mem)
      have eq := h _ _ (earlier (M:=N) idx armed to)
      simp only [mean,agree,eq.1,eq.2]
    · rename_i c a b _ _
      simp only [Bool.and_eq_true] at hit
      obtain ⟨⟨cond,yes⟩,no⟩ := hit
      let v := View.given g xs
      change either (@mean M p v c).yes (@mean M p v a) (@mean M p v b) =
        either (@mean N p v c).yes (@mean N p v a) (@mean N p v b)
      rw [ih armed cond]
      unfold either
      split
      · rename_i t
        exact ih (underGuard (M:=N) (p:=p) (yes:=true) (e:=c) armed (by simpa using t)) yes
      · rename_i t
        exact ih (underGuard (M:=N) (p:=p) (yes:=false) (e:=c) armed (by simpa using t)) no
    all_goals
      try simp only [Bool.and_eq_true] at hit
      first
      | exact (previous h).mean _ _ hit
      | simp only [mean,ih armed hit]
      | simp only [mean,ih armed hit.1,ih armed hit.2]
      | simp only [mean,ih armed hit.1.1,ih armed hit.1.2,ih armed hit.2]

theorem controlled (ok : check p n = true) : Controlled p := by
  intro i g idx xs M N agreed
  exact same idx agreed (fun _ h => by contradiction)
    (List.all_eq_true.mp ok (g,i) (List.mem_zipIdx_iff_getElem?.mpr idx))

theorem interpreted (ok : check p n = true) :
    Follows p (model p) ∧ ∀ M N, Follows p M → Follows p N → ∀ i xs, i < p.specFns.length →
    @Meaning.value M i xs = @Meaning.value N i xs ∧ @Meaning.truth M i xs = @Meaning.truth N i xs :=
  ⟨follows (controlled ok),fun _ _ => unique (controlled ok)⟩

#print axioms same
#print axioms controlled
#print axioms interpreted
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank
