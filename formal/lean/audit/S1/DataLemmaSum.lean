import DataGoalGen
import DataGoalMeaning

/-! The recursive sum used by the ledger. Check the actual Core equation
    and each instantiated replacement rule. No lemma declaration is used
    as a hypothesis. -/
namespace Makoto.S1.Raw.Full.Goal.SumLaw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def body : Spec → Bool
  | ⟨.If
      ⟨.Binary .Eq
        ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U64),_⟩,.MathInt,_⟩
        ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      ⟨.Int "0",.MathInt,_⟩
      ⟨.Binary .Add
        ⟨.Call 0 [⟨.SeqSubrange
          ⟨.Local 0,.Seq (.Int .U64),_⟩ ⟨.Int "0",.MathInt,_⟩
          ⟨.Binary .Sub ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U64),_⟩,.MathInt,_⟩
            ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,.Seq (.Int .U64),_⟩],.MathInt,_⟩
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U64),_⟩
          ⟨.Binary .Sub ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U64),_⟩,.MathInt,_⟩
            ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,.Int .U64,_⟩,.MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩ => true
  | _ => false

def recognized (p : Program) : Bool :=
  match p.specFns with
  | [f] => decide (f.params = [0] ∧ f.ret = .MathInt) && body f.body
  | _ => false

private def total (xs : List Image) : Int := (xs.map Image.num).sum
private def input (args : List Image) : List Image := ((args[0]?).getD Image.unit).children
private def front (xs : List Image) := xs.take (xs.length - 1)
private def last (xs : List Image) := (xs[xs.length - 1]?).getD (Image.int 0)

private theorem decompose {xs : List Image} (pos : 0 < xs.length) :
    total xs = total (front xs) + (last xs).num := by
  have hi : xs.length - 1 < xs.length := by omega
  have split := List.take_succ_eq_append_getElem hi
  rw [Nat.sub_add_cancel pos,List.take_length] at split
  unfold total
  conv => lhs; rw [split]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,front,last,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem replaceTotal {xs : List Image} {i : Nat} (v d : Image) (hi : i < xs.length) :
    total (xs.set i v) = total xs - ((xs[i]?).getD d).num + v.num := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [total]; omega
    | succ i =>
      have one := ih (i := i) (by simpa using hi)
      simp only [total] at one
      simp only [total,List.set_cons_succ,List.map_cons,List.sum_cons,List.getElem?_cons_succ]
      omega

variable {p : Program} {f : SpecFn}

private theorem parts (ok : recognized p = true) :
    ∃ f, p.specFns = [f] ∧ f.params = [0] ∧ body f.body = true := by
  unfold recognized at ok
  split at ok <;> try contradiction
  rename_i f only
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨f,only,ok.1.1,ok.2⟩

private theorem equation [Meaning] (params : f.params = [0]) (ok : body f.body = true) (args : List Image) :
    mean p (.given f args) f.body =
      if (input args).length = 0 then .int 0 else
        .int ((Meaning.value 0 [.node .list (front (input args))]).num + (last (input args)).num) := by
  have arg : (View.given f args).cur 0 = ((args[0]?).getD .unit) := by
    cases args <;> simp [View.given,params]
  generalize defn : f.body = e at ok ⊢
  unfold body at ok
  split at ok <;> try contradiction
  have m : isBool p .MathInt = false := rfl
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  simp only [mean,means,meanBinary,arg,m,zero,one,Option.getD_some,intOp,numeric,Image.numInt,
    Bool.false_eq_true,if_false,judgedYes]
  have test : Image.int ((input args).length : Int) = Image.int 0 ↔ (input args).length = 0 := by
    simp [Image.int]
  change either (Image.int ((input args).length : Int) = Image.int 0) (.int 0)
    (.int ((Meaning.value 0 [.node .list (slice (input args) 0 ((input args).length - 1))]).num +
      (nth (.int 0) (input args) ((input args).length - 1)).num)) = _
  rw [propext test]
  unfold either
  split
  · rfl
  · rename_i pos
    have positive : (1 : Int) ≤ (input args).length := by omega
    have small : ((input args).length - 1 : Int).toNat = (input args).length - 1 := by omega
    simp [slice,nth,positive,small,front,last]

private theorem evaluated [Meaning] (params : f.params = [0]) (ok : body f.body = true) (args : List Image)
    (step : (input args).length ≠ 0 →
      Meaning.value 0 [.node .list (front (input args))] = .int (total (front (input args)))) :
    mean p (.given f args) f.body = .int (total (input args)) := by
  rw [equation params ok]
  split
  · rename_i empty
    simp [List.length_eq_zero_iff.mp empty,total]
  · rename_i pos
    rw [step pos,Image.numInt,← decompose (by omega)]

/-- One meaning for all lists of arguments, even malformed ones. -/
@[reducible] def model : Meaning := ⟨fun _ args => .int (total (input args)),fun _ _ => False⟩

theorem follows (ok : recognized p = true) : Follows p model := by
  intro i g args at'
  obtain ⟨f,only,params,defn⟩ := parts ok
  rw [only] at at'
  cases i with
  | succ i => simp at at'
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
    subst g
    rw [@evaluated p f model params defn args (fun _ => rfl)]
    exact ⟨rfl,by change False ↔ _; simp [Image.yes,Image.int,Image.bool]⟩

variable [m : Meaning]

/-- Conversely the actual equation fixes every application of this function.
    Induct on the input length, independently of the lemma proof supplied
    with the package. -/
private theorem determined (eqs : Follows p m) (ok : recognized p = true) (args : List Image) :
    Meaning.value 0 args = .int (total (input args)) := by
  obtain ⟨f,only,params,defn⟩ := parts ok
  rw [(eqs 0 f args (by simp [only])).1]
  apply evaluated params defn
  intro _pos
  exact determined eqs ok [.node .list (front (input args))]
termination_by (input args).length
decreasing_by
  change (front (input args)).length < _
  simp only [front,List.length_take]
  omega

private def rhs (s i x : Term) :=
  Term.bin .add (.bin .sub (.app 0 (.cons s .nil)) (.get (.Int .U64) s i)) x

/-- Find a range premise for the actual index and the two copy equations
    connecting the checked access to the captured sequence. -/
private def bounded (hs : List Term) (s i : Term) : Bool :=
  decide (i.range .Usize ∈ hs) && hs.any fun
    | .bin .eq a original => decide (a = s) && hs.any fun
      | .bin .eq j b => decide (b = i ∧ j.lt (.len original) ∈ hs)
      | _ => false
    | _ => false

def accepts (p : Program) (g : Obligation) : Bool :=
  recognized p && decide (g.cls = .lemmaLaw) &&
  match g.claim with
  | .bin .eq (.app 0 (.cons (.set false s i x) .nil)) r => decide (r = rhs s i x) && bounded g.hyps s i
  | _ => false

private theorem inside {s i : Term} {hs : List Term} {ρ : Valuation}
    (ok : bounded hs s i = true) (hyps : ∀ h ∈ hs, h.holds p ρ) :
    0 ≤ (i.val p ρ).num ∧ (i.val p ρ).num < (s.val p ρ).children.length := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨range,h,mem,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a original
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨rfl,h,at',ok⟩ := ok
  split at ok <;> try contradiction
  rename_i j b
  obtain ⟨rfl,less⟩ := of_decide_eq_true ok
  have lo := hyps _ range
  have ss := hyps _ mem
  have ii := hyps _ at'
  have hi := hyps _ less
  rw [Term.range,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt] at lo
  rw [Term.holdsEq] at ss ii
  rw [Term.holdsLt,Term.valLen,Image.numInt,ii,← ss] at hi
  exact ⟨lo.1,hi⟩

theorem valid {g : Obligation} (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p := by
  intro ρ _ hyps
  unfold accepts at ok
  obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp ok
  have checked := (Bool.and_eq_true_iff.mp h).1
  generalize shape : g.claim = claim at ok ⊢
  split at ok <;> try contradiction
  rename_i s i x r
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨rfl,bounds⟩ := ok
  obtain ⟨lo,hi⟩ := inside bounds hyps
  simp only [rhs,Term.holdsEq,Term.valBin,Term.valApp,Term.valCons,Term.valSet,Term.valGet,Term.valNil,
    Image.childrenNode,determined eqs checked,Image.numInt,numeric]
  exact congrArg Image.int (by
    simp only [input,List.getElem?_cons_zero,Option.getD_some,Image.childrenNode,replace,nth,lo,if_true]
    apply replaceTotal
    omega)

#print axioms follows
#print axioms valid
end Makoto.S1.Raw.Full.Goal.SumLaw
