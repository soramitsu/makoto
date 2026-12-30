import HostProjectedOptionPackage

/-! Check arithmetic contract fields at their true source: an
    argument, old argument or return. Recover the selected child and
    its machine range from the source type, including refined records. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw Full
open Goal.WindowsMeaning Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {u : Goal.View} {γ : Scope}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {i j : Nat} {w : IntTy}
    {c : Clause} {m : Goal.Meaning} {v : Full.Value} {t : Store}
    {args : List Full.Value} {r s : Int} {ids : List Nat}

def source (γ : Scope) : Spec → Bool
  | ⟨.Local i,ty,_⟩ => decide (γ.param i = some ty)
  | ⟨.Result,ty,_⟩ => decide (γ.result = some ty)
  | ⟨.Old a,ty,_⟩ => decide (a.ty = ty) && source γ a
  | _ => false

def inspect (p : Schema.Program) (γ : Scope) : Spec → Bool
  | ⟨.Field a j,.Int w,_⟩ => field p a.ty j w && source γ a
  | ⟨.Bool _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Unit,_,_⟩ => true
  | ⟨.Int text,_,_⟩ => text.toInt?.isSome
  | ⟨.Lift a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Old a,_,_⟩
  | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ => inspect p γ a
  | ⟨.Binary b a c,_,_⟩ => decide (b ≠ .Div ∧ b ≠ .Mod) && inspect p γ a && inspect p γ c
  | ⟨.If d a b,_,_⟩ => inspect p γ d && inspect p γ a && inspect p γ b
  | e => source γ e

variable [m : Goal.Meaning]

def Reads (p : Schema.Program) (u : Goal.View) : Spec → Prop
  | ⟨.Field a j,.Int w,pos⟩ =>
    field p a.ty j w = true ∧ Rep p a.ty (Goal.mean p u a) ∧
    ∃ n, (Goal.mean p u a).children[j]? = some (.int n) ∧ Data.inRange w n = true ∧
      Goal.mean p u ⟨.Field a j,.Int w,pos⟩ = .int n
  | ⟨.Bool _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Unit,_,_⟩ => True
  | ⟨.Int text,_,_⟩ => text.toInt?.isSome = true
  | ⟨.Lift a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ => Reads p u a
  | ⟨.Old a,_,_⟩ => Reads p {u with cur := u.old} a
  | ⟨.Binary b a c,_,_⟩ => (b ≠ .Div ∧ b ≠ .Mod) ∧ Reads p u a ∧ Reads p u c
  | ⟨.If d a b,_,_⟩ => Reads p u d ∧ Reads p u a ∧ Reads p u b
  | e => Rep p e.ty (Goal.mean p u e)

theorem sound (ok : source γ e = true) : Sound p m γ e := by
  intro view good
  induction e using source.induct generalizing view <;>
    simp only [source,Bool.and_eq_true,decide_eq_true_eq] at ok
  · exact good.cur _ _ ok
  · exact good.result _ ok
  · rename_i ih
    obtain ⟨rfl,test⟩ := ok
    rw [Goal.mean]
    exact ih test _ (saved good)
  contradiction

theorem checked (ok : inspect p γ e = true) (valid : Fits p γ u) : Reads p u e := by
  induction e using inspect.induct generalizing u <;>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok <;> rw [Reads]
  all_goals first
    | exact ⟨ok.1,sound ok.2 u valid,projection ok.1 (sound ok.2) valid⟩
    | trivial
    | exact ok
    | (rename_i ih; exact ih ok valid)
    | (rename_i ih; exact ih ok (saved valid))
    | (rename_i a b; exact ⟨ok.1.1,a ok.1.2 valid,b ok.2 valid⟩)
    | (rename_i d a b; exact ⟨d ok.1.1 valid,a ok.1.2 valid,b ok.2 valid⟩)
    | exact sound ok u valid

#print axioms sound
#print axioms checked
end Makoto.S1.HostReserve.Projected.Fields
