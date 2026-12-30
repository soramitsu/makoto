import DataRankedWrite

/-! Read the stop condition and both branches of the source
    equation. The earlier declarations can have arbitrary meanings
    as long as they stay unchanged during this step. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Countdown
open Schema
open FiniteChain (Args)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def read (i : Nat) (f : SpecFn) : Bool :=
  match f.body with
  | ⟨.If ⟨.Binary .Eq ⟨.Local j,.MathInt,_⟩ rhs,_,_⟩ initial more,_,_⟩ =>
    match branch i more with
    | some (k,t) =>
      j == k.key && decide (f.params = k.params) && (limit k rhs).isSome &&
        says (Prefix.fixed i) initial && t.allowed (Prefix.fixed i)
    | _ => false
  | _ => false

variable {p : Program} {f : SpecFn} {i : Nat}

def Computes (p : Program) (i : Nat) (f : SpecFn) (b : Meaning) (r : Rule) : Prop :=
  ∀ (N : Meaning), Same N b (Prefix.fixed i) → ∀ xs,
    @mean N p (.given f xs) f.body = r.body (@Meaning.value N i) xs

theorem equation (ok : read i f = true) (p : Program) (b : Meaning) :
    ∃ r, Computes p i f b r := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i j _ rhs _ _ initial more _ _ shape
  split at ok <;> try contradiction
  rename_i k t hit
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl,params⟩,found⟩,closed⟩,allowed⟩ := ok
  obtain ⟨lim,h⟩ := Option.isSome_iff_exists.mp found
  let r : Rule := {
    index := fun xs => arg xs k.key
    limit := lim
    next := k.next
    initial := fun xs => @mean b p (.given f xs) initial
    apply := fun xs => t.apply p b (.given f xs)
    fixed := blank
    get := k.get
    stop := fun xs => (stop (p := p) (M := b) h params xs).2
    stays := fun _ => stays allowed _ _ _ }
  refine ⟨r,?_⟩
  intro N same xs
  have self := step (p := p) hit params allowed same xs
  rw [shape]
  simp only [mean,meanBinary,current params,(stop (M := N) (p := p) h params xs).1,
    FiniteChain.math,Bool.false_eq_true,if_false,judgedYes,same.mean initial _ closed,self]
  rfl

def Admits (p : Program) (i : Nat) (f : SpecFn) : Prop :=
  ∀ b : Meaning, ∃ v : Args → Image, ∀ N : Meaning, Same N b (Prefix.fixed i) →
    @Meaning.value N i = v → ∀ xs, v xs = @mean N p (.given f xs) f.body

theorem admits (ok : read i f = true) : Admits p i f := by
  intro b
  obtain ⟨r,eq⟩ := equation ok p b
  refine ⟨r.result,?_⟩
  intro N same row xs
  rw [eq N same xs,row,r.solves xs]

theorem agree {r : Rule} {b M : Meaning} (eq : Computes p i f b r)
    (sat : Follows p M) (same : Same M b (Prefix.fixed i)) (hit : p.specFns[i]? = some f)
    (xs : Args) (a : Int) (n : Nat) (finish : r.limit xs = .int a)
    (start : r.index xs = .int (a+n)) :
    @Meaning.value M i xs = r.result xs :=
  r.forced (fun ys => (sat i f ys hit).1.trans (eq M same ys)) xs a n finish start

#print axioms equation
#print axioms admits
#print axioms agree
end Makoto.S1.Raw.Full.Goal.Ranked.Countdown
