import Soundness
import Heap

/-! Heap transitions as instructions of the rules-2 control semantics. -/
namespace Makoto.S1.Allocations

structure State (σ : Type) where
  frame : σ
  oracle : Heap.Oracle
  next : Nat

variable {α σ V : Type}

def store (s : State σ) (write : σ → Heap.Reply α → σ) (r : Heap.Reply α) (n : Nat) :
    State σ :=
  { s with frame := write s.frame r, next := n }

def step (id : Fault) (read : σ → Heap.Call α) (write : σ → Heap.Reply α → σ)
    (s : State σ) : Except Fault (State σ) :=
  match Heap.run s.oracle s.next (read s.frame) with
  | none => .error id
  | some (r, n) => .ok (store s write r n)

/-- The transition consumes the exact allocation stream. The symbolic
    postcondition hides its position, so the proof of a continuation
    cannot depend on how many allocations a reservation attempted. -/
def op (id : Fault) (read : σ → Heap.Call α) (write : σ → Heap.Reply α → σ) :
    Op (State σ) where
  run s result := step id read write s = result
  domain s := Heap.declared (read s.frame) = true ∧ Heap.Pre (read s.frame)
  post s t := ∃ r n, Heap.Post (read s.frame) r ∧ t = store s write r n
  valid := by
    intro s h
    obtain ⟨r, n, done, post, _⟩ := Heap.run_spec h.2 s.oracle s.next
    have ok : step id read write s = .ok (store s write r n) := by simp [step, done]
    exact ⟨⟨_, ok⟩, fun _ run => ⟨_, run.symm.trans ok, r, n, post, rfl⟩⟩

theorem wp_iff {p : Program (State σ) V} {caller : Nat × State σ} {id : Fault}
    {read : σ → Heap.Call α} {write : σ → Heap.Reply α → σ}
    {Q : Post (State σ) V} {s : State σ} :
    wp p caller (.act (op id read write)) Q s ↔
    Heap.rules2Wp (read s.frame) (fun r => ∀ n, Q (store s write r n) .next) := by
  constructor
  · exact fun h => ⟨h.1.1, h.1.2, fun r post n => h.2 _ ⟨r, n, post, rfl⟩⟩
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    rintro _ ⟨r, n, post, rfl⟩
    exact h.2.2 r post n

structure Frame (α : Type) where
  v : Heap.Vec α
  x : α
  room : Bool

private def write (f : Frame α) : Heap.Reply α → Frame α
  | .reserved ok w => { f with v := w, room := ok }
  | .changed w => { f with v := w }
  | _ => f

private def reserve (item stride : Nat) : Code (State (Frame α)) Bool :=
  .act (op ⟨item, 0, "precondition", 0⟩ (fun f => .vecTryReserve f.v 1 stride) write)

private def push (item : Nat) : Code (State (Frame α)) Bool :=
  .act (op ⟨item, 1, "precondition", 0⟩ (fun f => .vecPush f.v f.x) write)

private def body (item stride : Nat) : Code (State (Frame α)) Bool :=
  .seq (reserve item stride)
    (.branch (fun s => s.frame.room)
      (.seq (push item) (.ret (fun _ => true)))
      (.ret (fun _ => false)))

def contract (s t : State (Frame α)) (ok : Bool) : Prop :=
  t.frame.x = s.frame.x ∧ t.frame.room = ok ∧ t.frame.v.Wf ∧
  (ok = true → t.frame.v.elems = s.frame.v.elems ++ [s.frame.x]) ∧
  (ok = false → t.frame.v = s.frame.v)

def appendProgram (α : Type) (stride : Nat) : Program (State (Frame α)) Bool where
  lookup item := {
    body := body item stride
    pre := fun s => s.frame.v.Wf
    post := contract
    total := true
  }
  order := measureOrder (fun _ => 0)

theorem append_goals (α : Type) (stride : Nat) : AllGoals (appendProgram α stride) := by
  intro id s wf
  change s.frame.v.Wf at wf
  change wp _ _ (.seq (reserve id stride) _) _ s
  rw [wp, reserve, wp_iff]
  have first := Heap.reservePush wf s.frame.x stride
  refine ⟨first.1, first.2.1, ?_⟩
  intro r post n
  have branch := first.2.2 r post
  obtain ⟨_, ok, w, rfl, _⟩ := post
  cases ok with
  | false =>
    change w = s.frame.v at branch
    subst w
    exact ⟨fun h => by contradiction, fun _ =>
      ⟨rfl, rfl, wf, fun h => by contradiction, fun _ => rfl⟩⟩
  | true =>
    change Heap.rules2Wp (.vecPush w s.frame.x) _ at branch
    refine ⟨fun _ => ?_, fun h => by contradiction⟩
    rw [wp, push, wp_iff]
    refine ⟨branch.1, branch.2.1, ?_⟩
    intro result fact k
    obtain ⟨u, rfl, valid, elems⟩ := branch.2.2 result fact
    exact ⟨rfl, rfl, valid, fun _ => elems, fun h => by contradiction⟩

theorem append_correct (α : Type) (stride : Nat) : Correct (appendProgram α stride) :=
  sound (append_goals α stride)

theorem run_op {p : Program (State σ) V} {id : Fault} {s : State σ}
    {read : σ → Heap.Call α} {write : σ → Heap.Reply α → σ} {r : Heap.Reply α} {k : Nat}
    (done : Heap.run s.oracle s.next (read s.frame) = some (r, k)) :
    Run p (.act (op id read write)) s (store s write r k) .next True := by
  exact .act (show step id read write s = .ok _ by simp [step, done])

def result (s : State (Frame α)) (ok : Bool) (w : Heap.Vec α) (n : Nat) :
    State (Frame α) :=
  { s with frame := { s.frame with room := ok, v := w }, next := n }

/-- The executable two-call test follows an actual path of the general
    semantics, with the same branch, mutable write-back and oracle cursor. -/
theorem run_append {s : State (Frame α)} {ok : Bool} {w : Heap.Vec α} {n : Nat}
    {stride : Nat} (item : Nat) (wf : s.frame.v.Wf)
    (seen : Heap.tryAppend s.oracle s.next stride s.frame.v s.frame.x = some (ok, w, n)) :
    ∃ g, Run (appendProgram α stride) ((appendProgram α stride).lookup item).body
      s (result s ok w n) (.ret ok) g := by
  let p := appendProgram α stride
  have first := (Heap.reservePush wf s.frame.x stride).2
  obtain ⟨r, k, reserveDone, reservePost, _⟩ := Heap.run_spec first.1 s.oracle s.next
  have after := first.2 r reservePost
  obtain ⟨_, success, v, rfl, _⟩ := reservePost
  have start : Run p (reserve item stride) s (store s write (.reserved success v) k) .next True := by
    apply run_op
    exact reserveDone
  cases success with
  | false =>
    simp [Heap.tryAppend, reserveDone] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    exact ⟨_, .seq start (.no rfl .ret)⟩
  | true =>
    change Heap.rules2Wp (.vecPush v s.frame.x) _ at after
    obtain ⟨r, j, pushDone, pushPost, _⟩ := Heap.run_spec after.2.1 s.oracle k
    obtain ⟨u, rfl, _⟩ := after.2.2 r pushPost
    simp [Heap.tryAppend, reserveDone, pushDone] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    refine ⟨True ∧ True ∧ True, .seq start (.yes rfl (.seq ?_ .ret))⟩
    apply run_op (r := .changed u) (k := j)
    exact pushDone

-- A mutation that unconditionally pushes after the reservation faults
-- on a refusal. Its entry is well formed and the first call completes.
private def unchecked (α : Type) : Program (State (Frame α)) Bool :=
  { appendProgram α 1 with lookup := fun item =>
      { (appendProgram α 1).lookup item with
        body := .seq (reserve item 1) (.seq (push item) (.ret (fun _ => true))) } }

private theorem unchecked_fault (x : α) : ¬ Correct (unchecked α) := by
  let s : State (Frame α) := ⟨⟨⟨[], 0⟩, x, false⟩, fun _ => false, 0⟩
  let t := { s with next := 1 }
  let err : Fault := ⟨0, 1, "precondition", 0⟩
  have bad : Run (unchecked α) ((unchecked α).lookup 0).body s t (.fault err) (True ∧ True) :=
    .seq (.act rfl) (.stop (.error rfl) (by intro h; cases h))
  intro valid
  have h := (valid.safe 0 s ⟨Nat.zero_le _, Nat.zero_le _⟩ t _ _ bad).2
  simp at h

example (x : α) : ¬ AllGoals (unchecked α) := fun h => unchecked_fault x (sound h)

end Makoto.S1.Allocations
