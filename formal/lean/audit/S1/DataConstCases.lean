import DataConst

/-! Constant byte loans, including the bytes of ECHO_PORT and the empty
    literal. Each rejected case changes a type, shape, literal or index. -/
namespace Makoto.S1.Raw.Full.Constant.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

private def loc : Span := ⟨0,0,0⟩
private def one (s : String) : Spec := ⟨.Int s,.Int .U8,loc⟩
private def arr (n : Nat) := Ty.Array (.Int .U8) n
private def decl (t : Ty) (v : Spec) : ConstDef := ⟨⟨"test","literal"⟩,t,v,false,loc⟩
private def init (n : Nat) (es : List Spec) : Spec := ⟨.Array es,arr n,loc⟩
private def singleton (e : Spec) := decl (arr 1) (init 1 [e])

private def sample : Program :=
  ⟨"test",[],[],[
    decl (arr 2) (init 2 [one "0",one "255"]),
    decl (arr 0) (init 0 []),
    decl (arr 9) (init 9 (["69","67","72","79","95","80","79","82","84"].map one)),
    decl (.Int .U8) (one "1"),
    singleton (one "-1"),
    singleton (one "256"),
    singleton (one "01"),
    singleton (one "12x"),
    decl (arr 1) (init 2 [one "0",one "1"]),
    decl (arr 2) (init 2 [one "0"]),
    decl (.Array (.Int .I8) 1) (init 1 [one "1"]),
    decl (arr 1) ⟨.Array [one "1"],.Array (.Int .I8) 1,loc⟩,
    singleton ⟨.Int "1",.Int .I8,loc⟩,
    decl (arr 1) ⟨.Local 0,arr 1,loc⟩,
    singleton ⟨.Local 0,.Int .U8,loc⟩],
    [],[],[],[],none⟩

theorem accepted : bytes sample 0 = some [0,255] ∧ bytes sample 1 = some [] ∧
    bytes sample 2 = some [69,67,72,79,95,80,79,82,84] := by cbv

theorem refused : (List.range 13).all (fun j => (bytes sample (j+3)).isNone) = true := by cbv

theorem loan : Static.Has sample false (.Slice (.Int .U8)) (value [0,255]) ∧
    (value [0,255]).live = true ∧ (value [0,255]).owners = [] :=
  ⟨typed accepted.1,live _,owners _⟩

#print axioms accepted
#print axioms refused
#print axioms loan
end Makoto.S1.Raw.Full.Constant.Cases
