import DataErasedCurrency

/-! Render all nine definition bodies from the decoded program.
    The comparison includes the arity, local types, recursion flag,
    return type and absence of unmodeled preconditions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema
open Varint (x conforms math bytes seq3 env vars fourInputs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6800000
attribute [local instance] money

abbrev digit := Varint.unary 0
abbrev digits := Varint.ternary 1
abbrev dec := Varint.ternary 2
abbrev run := Varint.binary 3
abbrev integer (s : Term) := run s (.len s)
abbrev formed := Varint.unary 4
abbrev accepted := Varint.unary 6

def byteBody : Term :=
  .test true (((Term.int 48).le (x 0)).and ((x 0).le (.int 57)))

def digitsBody : Term :=
  let i := Term.var (.bound (named 0))
  let bounds := ((Term.int 0).le (x 1)).and ((x 2).le (.len (x 0)))
  let guard := ((x 1).le i).and (i.lt (x 2))
  .test true (.bin .or ((x 2).le (x 1))
    (bounds.and (.all (named 0) .MathInt (guard.imp (digit (Formatter.read (x 0) i))))))

def decBody : Term :=
  let last := Formatter.minus (x 2) 1
  let bad := Term.bin .or ((x 1).lt (.int 0)) (.bin .gt (x 2) (.len (x 0)))
  .ite ((x 2).le (x 1)) (.int 0) (.ite bad (.int 0)
    (.bin .add (.bin .mul (dec (x 0) (x 1) last) (.int 10))
      (Formatter.minus (Formatter.read (x 0) last) 48)))

def runBody : Term :=
  let before := Formatter.minus (x 1) 1
  let prior := run (x 0) before
  let good := (((x 1).le (.len (x 0))).and (prior.eq before)).and
    (digit (Formatter.read (x 0) before))
  .ite ((x 1).le (.int 0)) (.int 0) (.ite good (x 1) prior)

def formedBody : Term :=
  let s := x 0
  let n := Term.len s
  let p := integer s
  let noZero := Term.bin .or (Formatter.nonzero s) (p.eq (.int 1))
  let dot := (Formatter.read s p).eq (.int 46)
  let frac := ((dot.and ((Formatter.plus p 2).le n)).and (n.le (Formatter.plus p 3))).and
    (digits s (Formatter.plus p 1) n)
  .test true (((((Term.int 1).le p).and (p.le n)).and noZero).and (.bin .or (p.eq n) frac))

def amountBody : Term :=
  let s := x 0
  let p := integer s
  let f := Formatter.minus (.bin .sub (.len s) p) 1
  let tails := dec s (Formatter.plus p 1) (.len s)
  .bin .add (.bin .mul (dec s (.int 0) p) (.int 100))
    (.ite (f.le (.int 0)) (.int 0) (.ite (f.eq (.int 1)) (.bin .mul tails (.int 10)) tails))

def acceptedBody : Term :=
  let n := Formatter.amount (x 0)
  .test true (((formed (x 0)).and ((Term.int 0).lt n)).and
    (n.le (.int 340282366920938463463374607431768211455)))

def canonicalBody : Term :=
  .test true ((accepted (x 0)).and ((Term.len (x 0)).eq (Formatter.plus (integer (x 0)) 3)))

def definitions (p : Program) :=
  conforms p 0 byteBody [.Int .U8] .Bool &&
  conforms p 1 digitsBody seq3 .Bool &&
  conforms p 2 decBody seq3 .MathInt true &&
  conforms p 3 runBody [bytes,math] .MathInt true &&
  conforms p 4 formedBody [bytes] .Bool &&
  conforms p 5 amountBody [bytes] .MathInt &&
  conforms p 6 acceptedBody [bytes] .Bool &&
  conforms p 7 canonicalBody [bytes] .Bool &&
  conforms p 8 Decimal.body [math] .MathInt true

def Equation (p : Program) (i : Nat) : Prop :=
  ∃ g, p.specFns[i]? = some g ∧ ∀ xs : List Image, xs.length = g.params.length →
    Meaning.value i xs = mean p (.given g xs) g.body ∧
    (Meaning.truth i xs ↔ (mean p (.given g xs) g.body).yes)

variable {p : Program} {g : SpecFn} {n i : Nat} {a b c d : Image} {t : Term}
    {args : List Ty} {ty : Ty} {rec' : Bool}

theorem shown (size : n ≤ 4) (ids : g.params = List.range n) :
    Shows p (env a b c d) (vars n) (.given g ([a,b,c,d].take n)) := by
  have atSlot : ∀ l u, (vars n).cur[l]? = some (some u) →
      u.val p (env a b c d) = (View.given g ([a,b,c,d].take n)).cur l := by
    intro l u eq
    match n,l with
    | _+5,_ => omega
    | 0,_ | 1,_+1 | 2,_+2 | 3,_+3 | 4,_+4 => simp [vars] at eq
    | 1,0 | 2,0 | 2,1 | 3,0 | 3,1 | 3,2 | 4,0 | 4,1 | 4,2 | 4,3 =>
      simp [vars] at eq
      subst u
      simp [View.given,ids,x,env] <;> rfl
  exact ⟨atSlot,atSlot,by simp [vars],by simp [vars]⟩

theorem equation (ok : conforms p i t args ty rec' = true)
    (spec : ∀ a b c d, t.val p (env a b c d) = interpret i ([a,b,c,d].take args.length)) :
    Equation p i := by
  obtain ⟨fn,idx,checks⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨size,params,_,_,_,_,rendered⟩ := of_decide_eq_true checks
  refine ⟨fn,idx,fun xs len => ?_⟩
  rw [params,List.length_range] at len
  obtain ⟨a,b,c,d,rfl⟩ := fourInputs len size
  have actual : t.val p (env a b c d) = mean p (.given fn ([a,b,c,d].take args.length)) fn.body :=
    renders fn.body (shown size params) rendered
  rw [← actual,spec]
  exact ⟨rfl,Iff.rfl⟩

#print axioms shown
#print axioms equation
end Makoto.S1.Raw.Full.Goal.Erased.Currency
