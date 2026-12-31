import HostTypedGroupEdges

/-! Carry the order checks through the complete supported expression
    language. Ranges are traversed as well as quantified propositions.
    Unsupported syntax is refused by the original expression checker. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

mutual
def visit (p : Program) (u : Scheme) (i : Nat) (facts : State) : Spec → Bool
  | ⟨.If c a b,_,_⟩ => visit p u i facts c &&
      visit p u i (arm facts c true) a &&
      visit p u i (arm facts c false) b
  | ⟨.Call j args,_,_⟩ => scanArgs p u i facts args &&
      edge p u i facts j args
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Some a,_,_⟩
  | ⟨.Field a _,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.Repeat a _,_,_⟩
  | ⟨.Tag a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => visit p u i facts a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
  | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ =>
    visit p u i facts a && visit p u i facts b
  | ⟨.Let k a b,_,_⟩ =>
    visit p u i facts a && visit p u i (bind facts k.id a) b
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    visit p u i facts a && visit p u i facts b && visit p u i facts c
  | ⟨.Array es,_,_⟩ | ⟨.SeqLit es,_,_⟩ | ⟨.Struct _ es,_,_⟩
  | ⟨.Variant _ _ es,_,_⟩ => scanArgs p u i facts es
  | ⟨.Match a arms,_,_⟩ => visit p u i facts a && scanArms p u i facts arms
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ =>
    scanBounds p u i facts bs && visit p u i (clear facts) a
  | e => says (fun _ => false) e
def scanArgs (p : Program) (u : Scheme) (i : Nat) (facts : State) : List Spec → Bool
  | [] => true
  | x::xs => visit p u i facts x && scanArgs p u i facts xs
def scanArms (p : Program) (u : Scheme) (i : Nat) (armed : State) : List SpecArm → Bool
  | [] => true
  | ⟨_,a⟩::rest => visit p u i (clear armed) a && scanArms p u i armed rest
def scanBounds (p : Program) (u : Scheme) (i : Nat) (armed : State) : List Binder → Bool
  | [] => true
  | ⟨_,_,_,some (lo,hi)⟩::bs =>
    visit p u i (clear armed) lo && visit p u i (clear armed) hi && scanBounds p u i armed bs
  | ⟨_,_,_,none⟩::bs => scanBounds p u i armed bs
end

def policy (u : Scheme) (i : Nat) (g : SpecFn) :=
  (rule u i).positions.all g.params.contains

def check (p : Schema.Program) (u : Scheme) :=
  decide (u.length = p.specFns.length) &&
    p.specFns.zipIdx.all fun (g,i) => policy u i g && visit p u i initial g.body

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}
variable {u : Scheme} {s : State} {f : SpecFn}

theorem atFn (ok : check p u = true) (idx : p.specFns[i]? = some g) :
    policy u i g = true ∧ visit p u i initial g.body = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (g,i)
    (List.mem_zipIdx_iff_getElem?.mpr idx))

theorem keyExists (ok : check p u = true) (idx : p.specFns[i]? = some g)
    (mem : key ∈ (rule u i).positions) : key ∈ g.params :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (atFn ok idx).1 key mem)

#print axioms atFn
#print axioms keyExists
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
