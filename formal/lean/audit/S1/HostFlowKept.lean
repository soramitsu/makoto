import HostFlowPositions
import DataGoalStack

/-! A successful top-level return
    must keep every exclusive parameter live. The flow invariant supplies
    the finish check independently of any symbolic contract. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n d site : Nat} {x y : Window} {s : Store} {b : Raw.Budget}
  {input : Calls.Oracle} {sp : Schema.Span} {slots : List Nat} {v : Full.Value}

theorem keptOnReturn {t : Store} {o : Option Schema.Operand} (selected : selection p slots = true)
    (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨.Return o,site,sp⟩,y))
    (run : Calls.perform p (Calls.boot f i s b input) (.Return o) =
      .ok {data := Calls.boot f i t b input,result := some v})
    (fresh : spent machine b (pos i x n spine) = false) : Goal.Kept f t := by
  obtain ⟨rs⟩ := Machine.possible (fun _ _ => [])
  have progress := advance (f := f) (closedCalls selected) inv fresh (Effects.World.finite []) rs
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found] at progress
  change Checked _ _ _ (Machine.ordinary _ (Calls.perform _ _ _)) _ at progress
  rw [run] at progress
  simp only [Machine.ordinary,Checked,Ends] at progress
  rcases progress.2 with ⟨_,wrong,_⟩ | ⟨_,r,_,finish,_⟩
  · contradiction
  have live := (Goal.fin finish (f := f) idx).2.2
  intro l loan
  exact live (l,some ⟨l,[]⟩) (List.mem_map.mpr ⟨l,Goal.exclusiveMem.mp loan,rfl⟩)

omit [Meaning] in
theorem returnAction {o : Option Schema.Operand} (idx : p.fns[i]? = some f) :
    Calls.perform p (Calls.boot f i s b input) (.Return o) = .error .invalid ∨
    ∃ v t, Wrapper.returned s o = some (v,t) ∧
      Calls.perform p (Calls.boot f i s b input) (.Return o) =
        .ok {data := Calls.boot f i t b input,result := some v} := by
  by_cases valid : ((Calls.touched (.Return o)).all fun l => !(Calls.viewsOf f).contains l) = true
  · cases o with
    | none => exact Or.inr ⟨Full.unit,s,rfl,by
        simp only [Calls.perform,Calls.boot,bindOk,mustOk,reqOk]
        exact ⟨f,idx,(),rfl,_,rfl,rfl⟩⟩
    | some a =>
      cases read : Full.readOperand s a with
      | none =>
        left
        simp only [Calls.perform,Calls.boot,idx,valid,Full.must,Full.require,↓reduceIte,read,Bind.bind,Except.bind]
      | some pair =>
        obtain ⟨value,out⟩ := pair
        refine .inr ⟨value,out,read,?_⟩
        simp only [Calls.perform,Calls.boot,bindOk,mustOk,reqOk,read]
        exact ⟨f,idx,(),valid,_,rfl,rfl⟩
  · left
    simp only [Calls.perform,Calls.boot,idx,valid,Full.must,Full.require,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]

#print axioms keptOnReturn
#print axioms returnAction
end Makoto.S1.HostLive.StaticFlow.Sequence
