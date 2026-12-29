import TaskSelectionBound

/-! Executable models of a mutex callback, atomic arithmetic, and
    a host call followed by a fork. The callback error and host
    answers are checked separately from the candidate execution. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Example
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

inductive Cursor where
  | ask
  | fork (v : Nat)
  | await
  | done (v : Nat)
  | mutex
  | lock
  | make
  | add
  | take
  | bad

def model : Machine Cursor Nat Nat where
  wrap _ x y := (x + y) % 256
  dispatch
    | .ask => .host (· = 17) .fork
    | .fork v => .spawn 8 (.done v) fun i => if i.isSome then .await else .done 0
    | .await => .join 2 8 .done
    | .done v => .ret v
    | .bad => .fault 41
    | .mutex => .newCell ⟨.mutex,5,7⟩ fun _ => .lock
    | .lock => .withLock 1 5 {
        body := fun x oracle out =>
          out = if oracle 0 then .ok (x+1,x) else .error (x+2)
        requires := fun _ => True
        ensures := fun x next v => next = x+1 ∧ v = x
        resume := .done }
    | .make => .newCell ⟨.atomic,5,254⟩ fun _ => .add
    | .add => .atomic 1 5 (.fetchAddWrap 4 fun _ => .take)
    | .take => .intoInner 1 .atomic 5 .done

abbrev Move := Decision Nat Nat
def parent : Move := (1,.normal {})
def child : Move := (2,.normal {})
def grant : Move := (1,.normal {grant := true})
def answer (x : Nat) : Move := (1,.normal {answer := some x})
def ok (x : Nat) : Move := (1,.normal {lock := some (fun _ => true,x,7)})
def err (x : Nat) : Move := (1,.failed (fun _ => false) x)
def boot (q : Cursor) : State Cursor Nat Nat := initial 0 q

def check : Bool := Id.run do
  let some (.exit 17) := play model (boot .ask) [answer 17,grant,child,parent,parent]
    | return false
  let some (.exit 0) := play model (boot .ask) [answer 17,parent,parent] | return false
  let some (.exit 7) := play model (boot .mutex) [parent,ok 8,parent] | return false
  let some (.fault 9) := play model (boot .mutex) [parent,err 9] | return false
  let some (.fault 41) := play model (boot .bad) [parent] | return false
  let some (.exit 2) := play model (boot .make) [parent,parent,parent,parent] | return false
  for ds in [[parent],[child],[answer 17,grant,parent],[answer 17,grant,child,child],
      [answer 17,parent,parent,parent],[err 9]] do
    if (play model (boot .ask) ds).isSome then return false
  for ds in [[err 9],[parent,parent],[parent,err 9,parent],[parent,child]] do
    if (play model (boot .mutex) ds).isSome then return false
  if (play model (boot .lock) [err 9]).isSome || (play model (boot .bad) [parent,parent]).isSome
    then return false
  return true

theorem checked : check = true := by decide

def locked : State Cursor Nat Nat :=
  .running ⟨Table.empty.push (.live 0 .lock),Table.empty.push ⟨.mutex,5,7⟩⟩

theorem lockGood : Valid model locked (ok 8) := by
  intro tag q live
  change some (Thread.live 0 Cursor.lock) = some (.live tag q) at live
  cases live
  exact ⟨7,fun _ => true,8,7,rfl,rfl,rfl⟩

theorem lockError : Valid model locked (err 9) := by
  intro tag q live
  change some (Thread.live 0 Cursor.lock) = some (.live tag q) at live
  cases live
  exact ⟨7,rfl,rfl⟩

theorem wrongReply : ¬ Valid model (boot .ask) (answer 16) := by
  intro h
  obtain ⟨v,eq,ok⟩ := h 0 .ask rfl
  cases eq
  contradiction

theorem wrongError : ¬ Valid model locked (err 10) := by
  intro h
  obtain ⟨v,eq,ran⟩ := h 0 .lock rfl
  change some (Cell.mk .mutex 5 7) = some ⟨.mutex,5,v⟩ at eq
  cases eq
  change Except.error 10 = (Except.error 9 : Except Nat (Nat × Nat)) at ran
  cases ran

theorem wrongWrite : ¬ Valid model locked (ok 7) := by
  intro h
  obtain ⟨v,o,x,y,eq,chosen,ran⟩ := h 0 .lock rfl
  change some (Cell.mk .mutex 5 7) = some ⟨.mutex,5,v⟩ at eq
  cases eq
  change some ((fun _ : Nat => true),7,7) = some (o,x,y) at chosen
  cases chosen
  change Except.ok (7,7) = (Except.ok (8,7) : Except Nat (Nat × Nat)) at ran
  cases ran

#print axioms checked
#print axioms lockGood
#print axioms lockError
#print axioms wrongReply
#print axioms wrongError
#print axioms wrongWrite

end Makoto.S1.Tasks.Selection.Terminal.Example
