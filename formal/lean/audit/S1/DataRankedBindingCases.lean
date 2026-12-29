import DataRankedCases

/-! Bound endpoints can be reused in a nested slice and the slice
    itself can be named. A shadowing declaration must replace the
    previous fact. Pattern arms and quantifiers start afresh. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Bindings
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def binder (n : Nat) (t : Ty) : Binder := ⟨n,"x",t,none⟩
def idx (n : Nat) : Spec := ⟨.Bound n,.MathInt,sp⟩
def stop : Spec := prop (.Binary .Eq (count 0) (lit "0"))
def cut (n : Nat) : Spec := part 0 (lit "0") (idx n)
def recur (e : Spec) : Spec := prop (.Call 0 [e])
def letIn (n : Nat) (t : Ty) (a b : Spec) : Spec := prop (.Let (binder n t) a b)

def named (n : Nat) (d : String) (e : Spec) : Program :=
  let last : Spec := ⟨.Binary .Sub (count 0) (lit d),.MathInt,sp⟩
  let body := prop (.If stop (prop (.Bool true)) (letIn n .MathInt last e))
  let f := decl "named" [0] body
  let typed := {f with locals := f.locals.map fun l => {l with ty := seq}}
  ⟨"named",["main"],[],[],[typed],[],[],[],none⟩

def check (n : Nat) (d : String) (e : Spec) :=
  recognized (named n d e) ⟨id,fun _ => 0⟩

def after (id : Nat) : Spec := letIn id seq (cut 0) (recur ⟨.Bound id,seq,sp⟩)

theorem namedCalls :
    check 0 "1" (recur (cut 0)) = true ∧
    check 0 "2" (after 1) = true ∧
    check 0 "1" (after 0) = true ∧
    check 0 "1" (letIn 1 .MathInt (lit "0") (recur (cut 0))) = true := by cbv

theorem refused :
    check 0 "0" (recur (cut 0)) = false ∧
    check 0 "-1" (recur (cut 0)) = false ∧
    check 1 "1" (recur (cut 0)) = false ∧
    check 0 "1" (letIn 0 .MathInt (count 0) (recur (cut 0))) = false ∧
    check 0 "1" (prop (.Forall [binder 0 .MathInt] (recur (cut 0)))) = false ∧
    check 0 "1" (prop (.Exists [binder 0 .MathInt] (recur (cut 0)))) = false ∧
    check 0 "1" (prop (.Match ⟨.Some (count 0),.Option .MathInt,sp⟩
      [⟨.Some (binder 0 .MathInt),recur (cut 0)⟩,⟨.None,prop (.Bool true)⟩])) = false := by cbv

#print axioms namedCalls
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Bindings
