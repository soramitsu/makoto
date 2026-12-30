import HostTypedIndexView

/-! Recognize the arithmetic of actual indexes and range endpoints.
    Unsupported terms provide no facts. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {q : Quantities} {g h : List Fact} {s t u : Expr} {k : Int} {i : Nat}
variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {σ : Names} {post : Bool} {j : Nat}

def number (p : Schema.Program) (r : Table) (f : Func) (post : Bool) (σ : Names) :
    Spec → Option Expr
  | ⟨.Int text,_,_⟩ => text.toInt?.map Expr.lit
  | ⟨.Local i,_,_⟩ => if exclusive f i then none else some (.arg i)
  | ⟨.Bound i,_,_⟩ => σ i
  | ⟨.Result,_,_⟩ => if post then some .ret else none
  | ⟨.Lift a,_,_⟩ => number p r f post σ a
  | ⟨.SeqLen a,_,_⟩ => extent p r f post a
  | ⟨.Binary .Add a b,_,_⟩ => do
    return .add (← number p r f post σ a) (← number p r f post σ b)
  | ⟨.Binary .Sub a b,_,_⟩ => do
    return .sub (← number p r f post σ a) (← number p r f post σ b)
  | _ => none

theorem exactNumber (defs : accepts p r = true) (ok : Context p f post σ q v)
    (hit : number p r f post σ e = some t) :
    (@mean (interpretation p r) p v e).num = val q t := by
  letI : Meaning := interpretation p r
  induction e using number.induct f post generalizing t <;>
    simp only [number] at hit <;> try contradiction
  · obtain ⟨n,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [mean,read,Image.numInt,val]
    rfl
  · split at hit <;> contradiction
  · rename_i no
    rw [if_neg no] at hit
    cases hit
    rw [mean]
    exact ok.localNow _ (Bool.eq_false_iff.mpr no)
  · rw [mean]
    exact ok.bound _ _ hit
  · rename_i yes
    rw [if_pos yes] at hit
    cases hit
    rw [mean]
    exact ok.result yes
  · split at hit <;> contradiction
  · rename_i subterm
    rw [mean]
    exact subterm hit
  · rw [mean,Image.numInt]
    exact measured defs ok hit
  all_goals
    rename_i left right
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,la,_,rb,rfl⟩ := hit
    rw [mean,meanBinary,Image.numInt,left la,right rb]
    rfl

theorem endpoint (defs : accepts p r = true) (ok : Context p f post emptyNames q v)
    (hit : number p r f post emptyNames e = some t) (i : Nat) (k : Int) :
    (@mean (interpretation p r) p v e).num = val (changed q i k) t := by
  have fresh : Context p f post emptyNames (changed q i k) v :=
    ⟨ok.localNow,ok.localOld,ok.sizeNow,ok.sizeOld,ok.result,ok.extent,ok.typed,
      fun _ _ h => by contradiction⟩
  exact exactNumber defs fresh hit

#print axioms exactNumber
#print axioms endpoint
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
