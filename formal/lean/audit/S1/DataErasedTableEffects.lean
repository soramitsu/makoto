import DataErasedTable

/-! All ordinary call effects are unchanged by the static projection
    of callee bodies. In particular, argument evaluation, borrowed
    views and the ownership transfer at return see the same slots. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable (p : Program)

theorem prepareEq (g : Func) (args : List Value) :
    Calls.prepare (table p) (layout g) args = Calls.prepare p g args := by
  simp only [Calls.prepare,init,typed,fitsEq];rfl

theorem shapeEq : Calls.shape (table p) = Calls.shape p := by
  funext state
  unfold Calls.shape
  apply congrArg (List.all state.acts)
  funext a
  rw [indexed]
  cases p.fns[a.fid]? with
  | none => rfl
  | some g => exact congrFun (typedEq p g) _

theorem finishEq : Calls.finish (table p) = Calls.finish p := by
  funext state val
  simp only [Calls.finish,Calls.intact,fitsEq,indexed]
  cases p.fns[state.live.fid]? <;> rfl

theorem answerEq : Calls.answer (table p) = Calls.answer p := by
  funext state t val
  simp only [Calls.answer,fitsEq,indexed]
  cases p.fns[state.live.fid]? <;> rfl

theorem elements (f : Func) :
    Calls.elems (table p) (layout f) = Calls.elems p f := by
  funext k
  simp only [Calls.elems,sliceEq];rfl

theorem served (s : Calls.State) (op : HeapOp) (g : Func) :
    Calls.serve (table p) s op (layout g) = Calls.serve p s op g := by
  funext dst i args ghosts
  simp only [Calls.serve,lendEq,elements,answerEq];rfl

theorem signature (g : Func) : Calls.signature (layout g) = Calls.signature g := by
  simp only [Calls.signature,layout,Option.isSome_map];rfl

theorem invokeEq (s : Calls.State) (dst : Option Nat) (i : Nat)
    (args : List Arg) (ghosts : List Spec) :
    Calls.call (table p) s dst i args ghosts = Calls.call p s dst i args ghosts := by
  simp only [Calls.call,indexed]
  cases p.fns[i]? with
  | none => rfl
  | some g =>
    simp only [Option.map_some,must,bind,Except.bind,lendEq,elements,signature];rfl

theorem accesses (g : Func) (dst : Option Nat) (args : List Arg) (ghosts : List Spec) :
    Calls.opOf (layout g) = Calls.opOf g ∧
    Calls.output (layout g) dst args ghosts = Calls.output g dst args ghosts ∧
    Calls.readTarget (layout g) dst args ghosts = Calls.readTarget g dst args ghosts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,body,_,_,_⟩ := g
  cases body <;> exact ⟨rfl,rfl,rfl⟩

theorem reaches : Calls.reach (table p) = Calls.reach p := by
  funext s dst i args ghosts
  simp only [Calls.reach,indexed]
  cases p.fns[i]? with
  | none => rfl
  | some g =>
    obtain ⟨op,output,read⟩ := accesses g dst args ghosts
    simp only [Option.map_some,must,bind,Except.bind,op,output,read,served,invokeEq]

theorem inside (f : Func) (s : Store) (k : StmtKind) :
    Calls.inside (layout f) s k = Calls.inside f s k := by
  cases k <;> rfl

theorem performed : Calls.perform (table p) = Calls.perform p := by
  funext state k
  simp only [Calls.perform,indexed]
  cases p.fns[state.live.fid]? with
  | none => rfl
  | some g =>
    simp only [Option.map_some,must,bind,Except.bind,inside,reaches,answerEq]

#print axioms prepareEq
#print axioms shapeEq
#print axioms finishEq
#print axioms answerEq
#print axioms invokeEq
#print axioms reaches
#print axioms performed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
