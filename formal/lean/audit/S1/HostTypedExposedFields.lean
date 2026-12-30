import HostTypedReadCases
import HostTypedStatsPost

/-! A refinement uses its underlying record as the field source.
    Check both indices in the stored object and derive exactly
    those two children of the logical image. The representation of
    a box would skip one layer, so the shape matters. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
open Schema HostLive EchoLock Goal.Package
open Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {p : Schema.Program} {m : Meaning} {w : View} {v : Value}
    {e a b : Spec} {x y : Int} {j : Nat} {c : Clause} {s : Span}

def operand : Spec → Spec
  | ⟨.Lift ⟨.Field ⟨.Coerce a,_,_⟩ j,t,s⟩,u,k⟩ => ⟨.Lift ⟨.Field a j,t,s⟩,u,k⟩
  | other => other

def expression (e : Spec) : Spec :=
  if Refinements.ordinary e then e
  else match e with
    | ⟨.Binary .Le a b,.Bool,k⟩ => ⟨.Binary .Le (operand a) (operand b),.Bool,k⟩
    | other => other

theorem cell (one : StatsConstructor.fieldAt v 1 = some x)
    (read : StatsConstructor.fieldAt v j = some y) :
    (image v).children[j]? = some (.int y) := by
  obtain ⟨k,xs⟩ := v
  rcases xs with _ | ⟨a,_ | ⟨b,es⟩⟩
  · simp [StatsConstructor.fieldAt,get] at one
  · simp [StatsConstructor.fieldAt,get] at one
  unfold StatsConstructor.fieldAt at read
  simp only [get,Option.bind_eq_bind] at read
  cases eq : (a::b::es)[j]? with
  | none => simp [eq] at read
  | some z =>
    simp [eq] at read
    split at read <;> try contradiction
    simp at read
    subst y
    rw [image,Image.children,List.getElem?_map,eq] <;> simp [image,label]

theorem viewLocal (ok : Counter.throughBase layout 2 j e = true)
    (cur : w.cur 0 = image v) (hit : (image v).children[j]? = some (.int y)) :
    @mean m p w (operand e) = .int y ∧ Specifications.Bounds.clear (operand e) = true := by
  unfold Counter.throughBase at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,rfl,_⟩ := of_decide_eq_true ok
  simp only [operand,mean,cur,hit,Option.getD_some,Specifications.Bounds.clear,and_self]

theorem viewResult (ok : StatsConstructor.resultField layout 2 j e = true)
    (cur : w.result = image v) (hit : (image v).children[j]? = some (.int y)) :
    @mean m p w (operand e) = .int y ∧ Specifications.Bounds.clear (operand e) = true := by
  unfold StatsConstructor.resultField at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,rfl,_⟩ := of_decide_eq_true ok
  simp only [operand,mean,cur,hit,Option.getD_some,Specifications.Bounds.clear,and_self]

#print axioms cell
#print axioms viewLocal
#print axioms viewResult
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
