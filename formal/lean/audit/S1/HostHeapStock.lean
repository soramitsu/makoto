import HostHeapCheck

/-! Appending names beyond the available step budget cannot affect
    an operation. A nonempty stock is necessary for a granted box
    and for a vector request, even if no name will be issued. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n m : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : HostBox.Memory obs} {o : Oracle} {extra : List Nat}

def grow (s : HostBox.Memory obs) (more : List Nat) : HostBox.Memory obs :=
  {s with stock := s.stock ++ more}

def extend (extra : List Nat) : X (HostBox.Change obs) → X (HostBox.Change obs)
  | .ok d => .ok {d with data := grow d.data extra}
  | .error e => .error e

def addNames (more : List Nat) (s : BoxOracle.State) := {s with stock := s.stock ++ more}

theorem install {s : BoxOracle.State} (has : 0 < s.stock.length) (l : Nat) (v : Schema.Operand) :
    BoxOracle.install o (addNames extra s) l v =
      (BoxOracle.install o s l v).map (addNames extra) := by
  cases stock : s.stock with
  | nil => simp [stock] at has
  | cons id ids =>
    cases inp : readOperand s.store v with
    | none => simp [BoxOracle.install,addNames,inp]
    | some pair =>
      obtain ⟨x,t⟩ := pair
      cases grant : o s.next <;>
        simp only [BoxOracle.install,addNames,inp,BoxOracle.draw,Heap.run,grant,stock,
          List.cons_append,ite_true,Bool.false_eq_true,ite_false,Option.bind_eq_bind,
          Option.bind_some,Option.pure_def] <;>
        cases Calls.result [] _ _ (some l) <;> rfl

theorem allocateMore (has : 0 < s.stock.length) (k : StmtKind) :
    allocate o p (grow s extra) k = (allocate o p s k).map (addNames extra) := by
  have eq : box (grow s extra) = addNames extra (box s) := rfl
  have nonempty : 0 < (box s).stock.length := has
  simp only [allocate,eq,install nonempty,show (grow s extra).host = s.host from rfl]
  cases p.fns[s.host.calls.live.fid]? <;> try rfl
  cases BoxOracle.select k <;> try rfl
  rename_i g z
  obtain ⟨l,i,v⟩ := z
  cases clear s.host.calls k <;> simp [guard]
  all_goals cases BoxOracle.inputType p g i <;> rfl

theorem normal (d : X (Machine.Change obs)) :
    HostBox.ordinary (grow s extra) d = extend extra (HostBox.ordinary s d) := by
  cases d <;> rfl

theorem boxMore (has : 0 < s.stock.length) (k : StmtKind) :
    HostBox.perform o p (grow s extra) k = extend extra (HostBox.perform o p s k) := by
  simp only [HostBox.perform,allocateMore has]
  cases HostBox.marked p k
  · exact normal _
  · cases allocate o p s k <;> rfl

theorem performMore (has : 0 < s.stock.length) (k : StmtKind) :
    HostReserve.perform o p (grow s extra) k = extend extra (HostReserve.perform o p s k) := by
  simp only [HostReserve.perform,boxMore has]
  cases HostReserve.marked p k
  · rfl
  · cases stock : s.stock with
    | nil => simp [stock] at has
    | cons i ids =>
      have eq : (grow s extra).stock = i :: (ids ++ extra) := by simp [grow,stock]
      simp only [ite_true,eq,show (grow s extra).host = s.host from rfl]
      cases prepare p s.host.calls k with
      | none => rfl
      | some a =>
        simp only [HostReserve.apply,commit,grow,extend,stock,List.cons_append]
        split <;> rfl

theorem effectMore (has : 0 < s.stock.length) (stack : Raw.Spine C) :
    effectAt cur (HostReserve.engine obs o) p f (grow s extra) stack =
      extend extra (effectAt cur (HostReserve.engine obs o) p f s stack) := by
  match stack with
  | [] => rfl
  | .loop _ phase _ :: _ => cases phase <;> first | rfl | exact normal _
  | .block x :: _ =>
    simp only [effectAt]
    cases cur.fetch x with
    | none => rfl
    | some pair => exact performMore has pair.1.kind

#print axioms effectMore
end Makoto.S1.HostReserve.VC.Bound
