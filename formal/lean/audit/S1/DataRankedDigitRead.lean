import DataRankedDigits

/-! Read the digit, multiplier and recursive arguments in a raw
    specification. The caller supplies the index of this declaration,
    so a recursive occurrence cannot silently name another function. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Digits
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def byte : Spec → Bool
  | ⟨.Lift ⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Local 1,_,_⟩,.Int .U8,_⟩,.MathInt,_⟩ => true
  | _ => false

def modulus : Spec → Option Int
  | ⟨.Binary .Mod a ⟨.Int d,.MathInt,_⟩,.MathInt,_⟩ => if byte a then d.toInt? else none
  | e => if byte e then some 0 else none

def call (i : Nat) : Spec → Bool
  | ⟨.Call j [⟨.Local 0,_,_⟩,
      ⟨.Binary .Add ⟨.Local 1,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩,
      ⟨.Binary .Sub ⟨.Local 2,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.MathInt,_⟩ =>
    i == j
  | _ => false

def body (i : Nat) : Spec → Option Code
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Int "0",_,_⟩,.Bool,_⟩ ⟨.Int "0",_,_⟩
      ⟨.Binary .Add a ⟨.Binary .Mul ⟨.Int d,.MathInt,_⟩ b,.MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩ => do
    let base ← d.toInt?
    guard (1 < base.natAbs && call i b)
    return ⟨base,← modulus a⟩
  | _ => none

def read (i : Nat) (f : SpecFn) : Option Code :=
  if f.params = [0,1,2] then body i f.body else none

variable {p : Program} {M : Meaning} {f : SpecFn} {i : Nat} {xs : List Image}
    {e : Spec} {c : Code} {k : Int}

private def aligned (v : View) (xs : List Image) : Prop :=
  v.cur 0 = arg xs 0 ∧ v.cur 1 = arg xs 1 ∧ v.cur 2 = arg xs 2

private theorem given (fp : f.params = [0,1,2]) (xs : List Image) :
    aligned (View.given f xs) xs := by
  match xs with
  | [] | [_] | [_,_] | _::_::_::_ => simp [aligned,View.given,fp,arg,List.lookup_cons]

private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem math : isBool p .MathInt = false := rfl
private theorem u8 : Goal.default p (.Int .U8) = .int 0 := rfl

variable {v : View}

private theorem readByte (ok : byte e = true) (env : aligned v xs) :
    (@mean M p v e).num = get xs := by
  unfold byte at ok
  split at ok <;> try contradiction
  simp only [mean,env.1,env.2.1,u8,get]

private theorem readMod (ok : modulus e = some k) (env : aligned v xs) :
    (@mean M p v e).num = get xs % k := by
  unfold modulus at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i valid
    simp only [mean,meanBinary,numeric,intOp,Image.numInt,ok,Option.getD_some]
    rw [readByte valid env]
  · split at ok <;> try contradiction
    rename_i valid
    cases ok
    rw [Int.emod_zero]
    exact readByte valid env

private theorem readCall (ok : call i e = true) (env : aligned v xs) :
    @mean M p v e = @Meaning.value M i (next xs) := by
  unfold call at ok
  split at ok <;> try contradiction
  simp only [beq_iff_eq] at ok
  rw [ok]
  simp only [mean,means,one,Option.getD_some,env.1,env.2.1,env.2.2,math,Bool.false_eq_true,if_false]
  rfl

theorem equation (ok : read i f = some c) (xs : List Image) :
    1 < c.base.natAbs ∧ @mean M p (.given f xs) f.body = step c (@Meaning.value M i) xs := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i fp
  have env := given fp xs
  generalize f.body = raw at ok ⊢
  unfold body at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨base,parse,_,valid,m,take,rfl⟩ := ok
  simp [guard] at valid
  obtain ⟨large,again⟩ := valid
  refine ⟨large,?_⟩
  simp only [mean,readCall (M := M) (p := p) again env,meanBinary,math,env.2.2,
    parse,zero,Option.getD_some,Bool.false_eq_true,if_false,judgedYes,Image.numInt,
    readMod (M := M) (p := p) take env]
  simp only [either,step]
  split <;> rfl

#print axioms equation
end Makoto.S1.Raw.Full.Goal.Ranked.Digits
