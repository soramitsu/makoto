import HostTaskRoundCounter

/-! Establish the initial value from the constructor operand and the
    actual seven scheduler selections. Never read a claimed final word
    to decide whether initialization succeeded. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {n : Nat} {d : Request} {bs : List UInt8}

def zeroOperand (d : Request) : Bool :=
  match d.atSite.arg,d.cell.kind,d.cell.tag with
  | .Const (.Int "0" .U64),.atomic,3 => true
  | _,_,_ => false

theorem zeroCell (made : make p a.budget q = some d) (operand : zeroOperand d = true) :
    d.cell = ⟨.atomic,3,residue 0⟩ := by
  have read := (prepared made).read
  unfold zeroOperand at operand
  split at operand <;> try contradiction
  rename_i arg kind tag
  rw [arg] at read
  have zero : Raw.Full.constant (.Int "0" .U64) = some (EchoCounter.word 0) := by cbv
  have orig : readOperand (store q) (.Const (.Int "0" .U64)) =
      some (EchoCounter.word 0,store q) := by simp [readOperand,zero]
  obtain ⟨v,_⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans orig))
  have same : d.cell = ⟨d.cell.kind,d.cell.tag,d.cell.value⟩ := rfl
  rw [kind,tag,v] at same
  exact same

def onlyNext (m : Mutex.Machine) : Nat → Mutex.Start → Bool
  | 0,_ => true
  | n+1,q => match m.dispatch q with
    | .next w => onlyNext m n w
    | _ => false

def zeroSequence (p : Schema.Program) (a : HostBox.Request emptyObs) (q : Mutex.Start) : Bool :=
  let m := fullDriver p a
  match m.dispatch q with
  | .newCell _ k =>
    match m.dispatch (k 1) with
    | .next u =>
      match m.dispatch u with
      | .next w =>
        match make p a.budget w with
        | some d => zeroOperand d && onlyNext m 3 (registered p a.budget w d 2)
        | none => false
      | _ => false
    | _ => false
  | _ => false

def zeroSetup (p : Schema.Program) (a : HostBox.Request emptyObs) : Bool :=
  match Dispatch.start p a with
  | .handoff q => zeroSequence p a q
  | _ => false

def selected (m : Mutex.Machine) (r : Mutex.Table) (n : Nat) :=
  Coverage.execute m (.running r) (List.replicate n (1,false))

theorem selectedNext (live : r.tasks.read 1 = some (.live 10 q))
    (step : m.dispatch q = .next w) : selected m r (n+1) = selected m (r.resume 1 10 w) n := by
  simp only [selected,Coverage.execute,List.replicate_succ,List.map_cons,Tasks.Selection.Terminal.play,
    Tasks.Selection.Terminal.runOne,Coverage.decision,live,step]
  rfl

def added (r : Mutex.Table) (c : Tasks.Cell Raw.Full.Value) (k : Nat → Mutex.Start) : Mutex.Table :=
  { r.resume 1 10 (k r.cells.next) with cells := r.cells.push c }

theorem selectedNew {c : Tasks.Cell Raw.Full.Value} {k : Nat → Mutex.Start}
    (live : r.tasks.read 1 = some (.live 10 q)) (step : m.dispatch q = .newCell c k) :
    selected m r (n+1) = selected m (added r c k) n := by
  simp only [selected,Coverage.execute,List.replicate_succ,List.map_cons,Tasks.Selection.Terminal.play,
    Tasks.Selection.Terminal.runOne,Coverage.decision,live,step]
  rfl

theorem stillZero (live : r.tasks.read 1 = some (.live 10 q)) (ok : onlyNext m n q = true)
    (start : Counter r 0) (done : selected m r n = some (.running t)) : Counter t 0 := by
  induction n generalizing q r with
  | zero =>
    change some (Tasks.State.running r) = some (Tasks.State.running t) at done
    cases done
    exact start
  | succ n ih =>
    rw [onlyNext] at ok
    split at ok <;> try contradiction
    rename_i w next
    rw [selectedNext live next] at done
    exact ih (r := r.resume 1 10 w) (by simp [Tasks.Pool.resume,Tasks.Table.put]) ok ⟨start.fresh,start.value⟩ done

def freshPool (q : Mutex.Start) : Mutex.Table :=
  ⟨Tasks.Table.empty.push (.live 10 q),Tasks.Table.empty⟩

theorem constructedZero (checked : zeroSequence p a q = true)
    (steps : Coverage.execute (fullDriver p a) (Tasks.initial 10 q)
      (List.replicate 7 (1,false)) = some (.running r)) : Counter r 0 := by
  simp only [zeroSequence] at checked
  split at checked <;> try contradiction
  rename_i c k first
  split at checked <;> try contradiction
  rename_i u second
  split at checked <;> try contradiction
  rename_i w third
  split at checked <;> try contradiction
  rename_i d made
  simp only [Bool.and_eq_true] at checked
  obtain ⟨operand,rest⟩ := checked
  have zero := zeroCell (a := a) made operand
  have fourth : (fullDriver p a).dispatch w = .newCell d.cell (registered p a.budget w d) := by
    simp only [fullDriver,machine,driver,made]
  change selected (fullDriver p a) (freshPool q) (6+1) = _ at steps
  let one := added (freshPool q) c k
  let two := one.resume 1 10 u
  let three := two.resume 1 10 w
  let four := added three d.cell (registered p a.budget w d)
  rw [selectedNew (r := freshPool q) rfl first] at steps
  rw [selectedNext (r := one) (n := 5) rfl second] at steps
  rw [selectedNext (r := two) (n := 4) rfl third] at steps
  rw [selectedNew (r := three) (n := 3) rfl fourth] at steps
  have initial : Counter four 0 := by
    refine ⟨by exact Nat.lt_succ_self 2,?_⟩
    change some d.cell = _
    rw [zero]
  exact stillZero (r := four) rfl rest initial steps

theorem initialCounter (ok : release bs a [] = some (p,r)) (check : zeroSetup p a = true) :
    Counter r 0 := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,done,rfl,rfl⟩ := ok
  simp only [series,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,done⟩ := done
  split at done <;> try contradiction
  rename_i q handoff
  simp only [zeroSetup,handoff] at check
  split at done <;> try contradiction
  rename_i u steps
  simp only [play] at done
  split at done <;> try contradiction
  cases done
  exact constructedZero check steps

#print axioms zeroCell
#print axioms selectedNext
#print axioms selectedNew
#print axioms stillZero
#print axioms constructedZero
#print axioms initialCounter

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
