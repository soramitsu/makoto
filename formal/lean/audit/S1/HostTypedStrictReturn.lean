import HostTypedDemandRoots

/-! Recover the result of an actual clause call in the declaration's
    strict carrier. A byte wraps modulo 256, the mask result wraps at
    32 bits, and the encoded pair has exactly two integer elements. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}
variable {args : List Value} {out : Value} {store : Store}
  {es : List Spec} {code : Raw.Block} {caller : Nat}
variable {sp : Span} {refs : Roots.References}

theorem addRange (x y : Int) : Data.inRange .U8 (WorkspaceModel.add8 x y) = true := by
  change decide (0 ≤ (x+y)%256 ∧ (x+y)%256 < 256) = true
  exact decide_eq_true (by omega)

theorem totalRange (xs : List Int) (n : Int) : Data.inRange .U8 (guardedTotal xs n) = true := by
  rw [guardedTotal]
  split
  · split <;> exact addRange _ _
  decide

theorem maskRange (x y : Int) : Data.inRange .U32 (wordMean .BitXor .U32 x y) = true := by
  have bound (n : Int) : Data.inRange .U32 (n % 4294967296) = true := by
    change decide (0 ≤ n % 4294967296 ∧ n % 4294967296 < 4294967296) = true
    exact decide_eq_true (by omega)
  exact bound (word 32 x ^^^ word 32 y : Nat)

theorem integerPair (len : xs.length = 2) : Carrier p (.Seq .MathInt) (row xs) := by
  apply Fit.slice
  · intro _
    rw [List.length_map,len]
    unfold most
    split <;> decide
  intro item mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Fit.math

def mask : Spec → Bool
  | ⟨.Machine .BitXor .U32 [_,_],_,_⟩ => true
  | _ => false

theorem maskBody (ok : mask e = true) : Carrier p (.Int .U32) (@mean m p v e) := by
  unfold mask at ok
  split at ok <;> try contradiction
  rw [mean]
  exact Fit.int (fun _ => maskRange _ _)

def result : Table → Nat → Nat → Schema.Ty → Spec → Bool
  | _,_,_,.MathInt,_ | _,_,_,.Bool,_ => true
  | .acyclic,_,_,.Seq .MathInt,e => pairBody e
  | .acyclic,_,_,.Int .U32,e => mask e
  | .total,0,2,.Int .U8,_ | .total,1,2,.Int .U8,_ => true
  | _,_,_,_,_ => false

noncomputable def returned (p : Schema.Program) (r : Table) (i : Nat)
    (t : Schema.Ty) (ds : List Image) :=
  let m := interpretation p r
  if isBool p t then judged (@Meaning.truth m i ds) else @Meaning.value m i ds

theorem byte {ds : List Image} (id : i = 0 ∨ i = 1) (len : ds.length = 2) :
    Carrier p (.Int .U8) (returned p .total i (.Int .U8) ds) := by
  match ds with
  | [a,b] =>
    rcases id with rfl|rfl
    · exact Fit.int (fun _ => addRange _ _)
    exact Fit.int (fun _ => totalRange _ _)
  | [] | [_] | _::_::_::_ => simp at len

theorem strictReturn (defs : accepts p r = true)
    (idx : p.specFns[i]? = some g) (call : Specifications.call p r i es t = true)
    (ok : result r i es.length t g.body = true) (len : ds.length = es.length) :
    Carrier p t (returned p r i t ds) := by
  have shape : Rep p t (returned p r i t ds) := Specifications.application defs call len
  have equation (h : r = .acyclic) :
      returned p r i t ds =
        (if isBool p t then judged (@Meaning.truth (interpretation p r) i ds)
         else @mean (interpretation p r) p (.given g ds) g.body) := by
    subst r
    have law : Follows p (interpretation p .acyclic) :=
      meaningFollows (Bool.and_eq_true_iff.mp defs).1
    simp only [returned,(law _ _ _ idx).1]
  rw [← len] at ok
  unfold result at ok
  split at ok <;> try contradiction
  · obtain ⟨n,eq⟩ := shape
    rw [eq]
    exact Fit.math
  · obtain ⟨b,eq⟩ := shape
    rw [eq]
    exact Fit.bool
  · rw [equation rfl,if_neg (show ¬isBool p (.Seq .MathInt) = true from by intro h; contradiction)]
    obtain ⟨_,eq,two⟩ := pairProduced (m:=interpretation p .acyclic) (p:=p) (view:=.given g ds) ok
    rw [eq]
    exact integerPair two
  · rw [equation rfl,if_neg (show ¬isBool p (.Int .U32) = true from by intro h; contradiction)]
    exact maskBody ok
  · exact byte (.inl rfl) (by assumption)
  · exact byte (.inr rfl) (by assumption)

#print axioms totalRange
#print axioms maskRange
#print axioms strictReturn
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
