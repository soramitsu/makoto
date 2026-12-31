import HostTypedDemandWitness

/-! Traverse the selected branch, including call arguments. The list
    contains all invocations of the same specification function, in
    evaluation order. Unsupported shapes fail the traversal. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}

abbrev Next := Option (List (List Image))

def append (a b : Next) : Next := do return (← a) ++ (← b)

open Classical in
noncomputable def edges (p : Schema.Program) (m : Meaning) (v : View) (i : Nat) :
    Spec → Next
  | ⟨.Local _,_,_⟩ | ⟨.Int _,_,_⟩ => some []
  | ⟨.Lift a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Machine .Cast _ [a],_,_⟩ => edges p m v i a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine .AddWrap _ [a,b],_,_⟩ =>
    append (edges p m v i a) (edges p m v i b)
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    append (edges p m v i a) (append (edges p m v i b) (edges p m v i c))
  | ⟨.If c a b,_,_⟩ =>
    append (edges p m v i c)
      (if (@mean m p v c).yes then edges p m v i a else edges p m v i b)
  | ⟨.Call j [a],_,_⟩ =>
    append (edges p m v i a) (some (if i = j then [@means m p v [a]] else []))
  | ⟨.Call j [a,b],_,_⟩ =>
    append (append (edges p m v i a) (edges p m v i b))
      (some (if i = j then [@means m p v [a,b]] else []))
  | _ => none

def rank : List Image → Nat
  | [s] => s.children.length
  | [_,n] => n.num.toNat
  | _ => 0

def Closed (p : Schema.Program) (m : Meaning) (i : Nat) (g : SpecFn) (ds : List Image) :=
  ∃ next, edges p m (.given g ds) i g.body = some next ∧ next.length ≤ 1 ∧
    ∀ es ∈ next, Ready p i g es ∧ rank es < rank ds

theorem stopped (seen : edges p m (.given g ds) i g.body = some []) : Closed p m i g ds :=
  ⟨[],seen,by decide,fun _ mem => by contradiction⟩

theorem step {es : List Image}
    (seen : edges p m (.given g ds) i g.body = some [es]) (next : Ready p i g es)
    (less : rank es < rank ds) : Closed p m i g ds := by
  refine ⟨[es],seen,by simp,fun other mem => ?_⟩
  cases List.mem_singleton.mp mem
  exact ⟨next,less⟩

theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1

theorem decimalEdges (ok : EchoDecimal.body e = true) :
    edges p m v 0 e = some
      (if (v.cur 1).num ≤ 0 then []
       else if (v.cur 1).num > (v.cur 0).children.length then []
       else [[v.cur 0,.int ((v.cur 1).num - 1)]]) := by
  unfold EchoDecimal.body at ok
  split at ok <;> try contradiction
  unfold EchoDecimal.boundedStep at ok
  split at ok <;> try contradiction
  obtain ⟨scale,part⟩ := Bool.and_eq_true_iff.mp ok
  unfold EchoDecimal.scaled at scale
  split at scale <;> try contradiction
  unfold EchoDecimal.digit at part
  split at part <;> try contradiction
  unfold EchoDecimal.predecessor at scale part
  split at scale <;> try contradiction
  split at part <;> try contradiction
  subst_vars
  simp [edges,append,mean,means,Image.yes,meanBinary,compared,numeric,intOp,zero,one]
  split
  · rfl
  split <;> rfl

theorem echo (ok : EchoDecimal.body g.body = true) (params : g.params = [0,1])
    (typesOK : types g = [.Seq (.Int .U8),.MathInt]) (rt : route g = some .free)
    (ready : Ready p 0 g ds) : Closed p m 0 g ds := by
  obtain ⟨idx,⟨order,typed⟩,_⟩ := ready
  rw [typesOK] at typed
  match ds with
  | [s,n] =>
    obtain ⟨seq,num,_⟩ := typed
    cases num with
    | @math k =>
      have found := decimalEdges (p:=p) (m:=m) (v:=.given g [s,.int k]) ok
      have root : (View.given g [s,.int k]).cur 0 = s := by simp [View.given,params,List.lookup_cons]
      have cursor : (View.given g [s,.int k]).cur 1 = .int k := by simp [View.given,params,List.lookup_cons]
      rw [root,cursor,Image.numInt] at found
      split at found
      · exact stopped found
      rename_i live
      split at found
      · exact stopped found
      apply step found
      · refine ⟨idx,⟨order,?_⟩,g,.free,idx,rt,trivial⟩
        rw [typesOK]
        exact ⟨seq,Fit.math,trivial⟩
      simp only [rank,Image.numInt]
      omega
  | [] | [_] | _::_::_::_ => simp [Fits] at typed

#print axioms decimalEdges
#print axioms echo
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
