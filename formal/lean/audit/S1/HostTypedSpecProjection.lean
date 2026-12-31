import HostTypedSpecScope
import HostTypedSpecArithmetic

/-! Precise meanings at the four sites where the untyped semantics
    has a fallback. There is an actual field or option payload whenever
    selected. Indexing uses the documented total sequence operation. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}
    {sp : Span} {z : Binder}

def Sound (p : Schema.Program) (m : Meaning) (γ : Scope) (a : Spec) : Prop :=
  ∀ v, Fits p γ v → Rep p a.ty (@mean m p v a)

theorem projection (ok : field p a.ty i w = true) (shape : Sound p m γ a)
    (valid : Fits p γ view) :
    ∃ n, (@mean m p view a).children[i]? = some (.int n) ∧ Data.inRange w n = true ∧
      @mean m p view ⟨.Field a i,.Int w,sp⟩ = .int n := by
  obtain ⟨n,entry,range⟩ := projected ok (shape _ valid)
  exact ⟨n,entry,range,by rw [mean,entry]; rfl⟩

theorem seqGet (ok : integral t = true) (xs : List Int) (n : Int) :
    nth (Goal.default p t) (row xs).children n = .int (Makoto.Seq.get xs n) := by
  have zero : Goal.default p t = .int 0 := by cases t <;> first | contradiction | rfl
  rw [zero]
  exact readRow _ _

theorem indexed (ok : integral t = true) (seq : a.ty = .Seq t) (index : b.ty = .MathInt)
    (list : Sound p m γ a) (number : Sound p m γ b) (valid : Fits p γ view) :
    ∃ xs n, @mean m p view a = row xs ∧ @mean m p view b = .int n ∧
      @mean m p view ⟨.SeqIndex a b,t,sp⟩ = .int (Makoto.Seq.get xs n) := by
  have left := list _ valid
  have right := number _ valid
  rw [seq] at left
  rw [index] at right
  obtain ⟨xs,source⟩ := left
  obtain ⟨n,atIndex⟩ := right
  exact ⟨xs,n,source,atIndex,by rw [mean,source,atIndex,Image.numInt,seqGet ok]⟩

def optionArms (z : Binder) (yes no : Spec) : List SpecArm :=
  [⟨.Some (some z),yes⟩,⟨.None,no⟩]

theorem matchSome {n : Int} (ty : e.ty = .Option (.Int w))
    (found : @mean m p view e = .node .some [.int n]) :
    @mean m p view ⟨.Match e (optionArms z a b),t,sp⟩ =
      @mean m p (view.bind z.id (.int n)) a := by
  simp only [Bool.false_eq_true,if_false,if_true,Nat.one_ne_zero,mean,optionArms,meanArms,found,ty,final,Matches,tagged,either,View.names,
    View.parts,variantOf,inside,chosen,List.getElem?_cons_zero,Option.getD_some]

theorem matchNone (ty : e.ty = .Option (.Int w))
    (found : @mean m p view e = .node .none []) :
    @mean m p view ⟨.Match e (optionArms z a b),t,sp⟩ = @mean m p view b := by
  simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_ne_one,mean,optionArms,meanArms,found,ty,final,Matches,tagged,either,View.names,
    View.parts,variantOf]

theorem matchesOption (ty : e.ty = .Option (.Int w)) (shape : Sound p m γ e)
    (valid : Fits p γ view) :
    (@mean m p view e = .node .none [] ∧
      @mean m p view ⟨.Match e (optionArms z a b),t,sp⟩ = @mean m p view b) ∨
    ∃ n, @mean m p view e = .node .some [.int n] ∧ Data.inRange w n = true ∧
      @mean m p view ⟨.Match e (optionArms z a b),t,sp⟩ =
        @mean m p (view.bind z.id (.int n)) a := by
  have item := shape _ valid
  rw [ty] at item
  rcases optionValue item with no | ⟨n,yes,range⟩
  · exact .inl ⟨no,matchNone ty no⟩
  exact .inr ⟨n,yes,range,matchSome ty yes⟩

#print axioms projection
#print axioms indexed
#print axioms matchesOption
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
