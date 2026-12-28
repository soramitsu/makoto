import HostTaskMachine

/-! Existing task actions have identical obligations when a task
    may also contain a suspended call. A decoded call has its own
    verification condition and retains all caller permissions. -/
namespace Makoto.S1.HostReserve.VC.Scheduled
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V : Type} {p : Schema.Program} {obs : Obs} {q : Q} {tag : Tasks.Tag}

variable {D : Driver Q V obs} {S : Spec Q V} {f : Func} {b : Raw.Budget}
  {c : Control} {s : State} {n : Nat} {limit : Bool}


def normal (D : Driver Q V obs) : Tasks.Machine Q V Raw.Full.Fault where
  dispatch q := match D.issue q with
    | .schedule a => a
    | .call _ => .next q
  wrap := D.wrap

variable {a : Tasks.Action Q V Raw.Full.Fault}

theorem sameGoals :
    (suspend a).goals (machine p D) (spec p D S) tag ↔
      a.goals (normal D) S.toSpec tag := by
  cases a <;> try rfl
  case withLock =>
    exact ⟨fun h => ⟨h.pre,h.progress,h.callee,h.post⟩,fun h => ⟨h.pre,h.progress,h.callee,h.post⟩⟩
  case atomic _ _ op => cases op <;> rfl

theorem sameReplies : Replies (suspend a) ↔ Replies a := by cases a <;> rfl

theorem sameTransfer [DecidableEq V] :
    Transfer (rights S.permits) (machine p D) (.task q) (suspend a) ↔
      Transfer S.permits (normal D) q a := by
  cases a <;> try rfl
  case atomic _ _ op => cases op <;> rfl

def rules [DecidableEq V] (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V) :=
  ∀ tag q, S.frame tag q →
    match D.issue q with
    | .schedule a => a.goals (normal D) S.toSpec tag ∧ Transfer S.permits (normal D) q a ∧ Replies a
    | .call input => ready p D S tag q input

theorem initial {a : Input} (ok : ready p D S tag q a) : holds p D S tag (start p q a) := by
  obtain ⟨limit,stops,pos,f,c,m,idx,first,prepared,run⟩ := ok
  have begin : Machine.VC.initial p a.fid a.args = some (f,c,m) := by
    simp [Machine.VC.initial,idx,first,prepared]
  simp only [start,Nat.ne_of_gt pos,ite_false,begin]
  exact ⟨limit,stops,run⟩

theorem retain {a : Input} : Keep (rights S.permits) (.task q) (start p q a) := by
  unfold start
  split
  · exact fun _ h => h
  split
  · exact fun _ h => False.elim h
  · exact fun _ h => h

theorem holdNext {d : X Change} (stops : limit = true → allowed D S tag q .limit)
    (ok : follow Raw.machine p b limit (Bound.visiblePost (post D S tag q) p f)
      (generate Raw.machine p f obs b limit (Bound.visiblePost (post D S tag q) p f) n) c d) :
    holds p D S tag (update p q f b n c d) := by
  cases d with
  | error why =>
    rw [follow] at ok
    rw [update,if_pos ok.1]
    exact stops ok.2
  | ok d =>
    simp only [follow] at ok
    simp only [update,ok.1,ite_true]
    cases st : (Raw.step Raw.machine p b d.advice c).status <;> cases ret : d.result <;>
      simp only [st,ret] at ok <;> try exact False.elim ok.2
    · exact ⟨limit,stops,ok.2⟩
    · simp only [ok.2.1,ite_true]
      exact ok.2.2

theorem keepNext {d : X Change} :
    Keep (rights S.permits) (.task q) (update p q f b n c d) := by
  cases d <;> simp only [update] <;> (repeat' split) <;>
    first | exact fun _ h => h | exact fun _ h => False.elim h

#print axioms sameTransfer
#print axioms holdNext
end Makoto.S1.HostReserve.VC.Scheduled
