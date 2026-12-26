import EchoLock

/-! The under-lock action runs the actual closure with the cell read by
    Tasks.Fire. The callee and its helper have no allocation or host calls.
    Only the two shared arguments and cell identity are captured in advance.
    No evidence predicate decides operational success. -/
namespace Makoto.S1.EchoLock
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Q := Stacks.Stack Frame V
abbrev K := Stacks.Kont Frame V
abbrev Model := Makoto.S1.Program Frame V
abbrev Pool := Tasks.Pool Q V
abbrev Machine := Tasks.Machine Q V Makoto.S1.Fault
abbrev State := Tasks.State Q V Makoto.S1.Fault

def call (p : Schema.Program) (b : Raw.Budget) (n : Nat) (q : Request) (s : Frame) :
    Tasks.Lock Frame V Makoto.S1.Fault where
  body old _ out := run p b n q old = out
  requires old := statsValue old = true
  ensures old new result := ∃ o, Evidence p b n q old new result o
  resume _ := s

def action (p : Schema.Program) (b : Raw.Budget) (n : Nat) (stmt : Stmt) (s : Frame) :
    Tasks.Action Frame V Makoto.S1.Fault :=
  match capture p stmt s with
  | none => .fault ⟨7,stmt.site,"unsupported echo lock",1⟩
  | some q => .withLock q.id 2 (call p b n q s)

def request (model : Model) (p : Schema.Program) (b : Raw.Budget) (n : Nat)
    (stmt : Stmt) (s : Frame) (k : K) : Stacks.Request Frame V :=
  Stacks.request model k (action p b n stmt s)

def publish (r : Pool) (i t : Nat) (s : Frame) (k : K) (id : CellId) (x : V) : Pool :=
  (r.resume i t (Stacks.resume k s)).replaceCell id (some ⟨.mutex,2,x⟩)

def commit (r : Pool) (i t : Nat) (s : Frame) (k : K) (id : CellId) :
    Except Makoto.S1.Fault (V × V) → State
  | .error why => .fault why
  | .ok (after,_) => .running (publish r i t s k id after)

variable {p : Schema.Program} {b : Raw.Budget} {n : Nat} {q : Request} {s : Frame}
  {stmt : Stmt} {m : Machine} {model : Model} {r : Pool} {i t : Nat} {k : K}
  {old new result : V} {out : State}

theorem statsFree (ok : statsValue old = true) : old.owners = [] := by
  unfold statsValue at ok
  split at ok <;> try contradiction
  simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]

theorem dispatched (ok : capture p stmt s = some q) :
    request model p b n stmt s k = .withLock q.id 2 (Stacks.under k (call p b n q s)) := by
  rw [request,action,ok]
  rfl

/-- For a present cell the firing relation has exactly one outcome.
    In particular driver rejection is a real fault, never a successful
    no-op on the old contents. -/
theorem fire (ok : capture p stmt s = some q) (found : r.cells.read q.id = some ⟨.mutex,2,old⟩) :
    Tasks.Fire m r i t (request model p b n stmt s k) out ↔
      out = commit r i t s k q.id (run p b n q old) := by
  rw [dispatched ok]
  constructor
  · intro ran
    cases ran with
    | withLock at' body =>
      rw [found] at at'
      cases at'
      change run _ _ _ _ _ = .ok _ at body
      rw [body]; rfl
    | lockFault at' body =>
      rw [found] at at'
      cases at'
      change run _ _ _ _ _ = .error _ at body
      rw [body]; rfl
  · rintro rfl
    cases ran : run p b n q old with
    | error why => exact .lockFault (oracle := fun _ => false) found ran
    | ok pair =>
      obtain ⟨after,result⟩ := pair
      exact .withLock (oracle := fun _ => false) found ran

theorem wrongCell (ok : capture p stmt s = some q)
    (absent : ∀ old, r.cells.read q.id ≠ some ⟨.mutex,2,old⟩) :
    ¬ Tasks.Fire m r i t (request model p b n stmt s k) out := by
  rw [dispatched ok]
  intro ran
  cases ran with
  | withLock found _ | lockFault found _ => exact absent _ found

theorem contents :
    (publish r i t s k q.id new).cells.read q.id = some ⟨.mutex,2,new⟩ := by
  simp [publish,Tasks.Pool.replaceCell,Tasks.Table.put]

theorem otherCell {j : CellId} (ne : j ≠ q.id) :
    (publish r i t s k q.id new).cells.read j = r.cells.read j := by
  simp [publish,Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Pool.resume,ne]

theorem resumed : (publish r i t s k q.id new).tasks.read i = some (.live t (Stacks.resume k s)) := by
  simp [publish,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]

/-- Every continuing lock transition has execution evidence for the
    specific cell loaded by this firing, even if it changed after dispatch. -/
theorem published {after : Pool} (ok : capture p stmt s = some q)
    (found : r.cells.read q.id = some ⟨.mutex,2,old⟩) (valid : statsValue old = true)
    (ran : Tasks.Fire m r i t (request model p b n stmt s k) (.running after)) :
    ∃ new result o, after = publish r i t s k q.id new ∧
      after.cells.read q.id = some ⟨.mutex,2,new⟩ ∧ Evidence p b n q old new result o := by
  have eq := (fire ok found).mp ran
  cases done : run p b n q old with
  | error => rw [done] at eq; contradiction
  | ok pair =>
    obtain ⟨new,result⟩ := pair
    rw [done] at eq
    cases eq
    obtain ⟨o,proof⟩ := evidence (captured ok).1 (statsFree valid) done
    exact ⟨new,result,o,rfl,contents,proof⟩

/-- The remaining semantic obligation for a local Stacks.allowed proof.
    This premise is deliberately universal over the old cell. It is not
    obtained by sampling concrete runs or by assuming a fresh lock value. -/
def Preserves (p : Schema.Program) (b : Raw.Budget) (n : Nat) (q : Request) :=
  ∀ old, statsValue old = true → ∃ new result,
    run p b n q old = .ok (new,result) ∧ statsValue new = true

theorem allowed {op : Makoto.S1.Op Frame} {d : Stacks.Driver Frame V}
    (ok : capture p stmt s = some q) (safe : Preserves p b n q)
    (spec : ∀ x, d.cell 2 x ↔ statsValue x = true) (resume : op.run s (.ok s)) :
    Stacks.allowed model d op s (action p b n stmt s) := by
  rw [action,ok]
  refine ⟨fun x inside => (spec x).mp inside,?_,?_,?_⟩
  · intro x _ good choices
    obtain ⟨new,result,done,_⟩ := safe x good
    exact ⟨new,result,done⟩
  · intro x _ good choices outcome ran
    obtain ⟨new,result,done,preserves⟩ := safe x good
    change run p b n q x = outcome at ran
    exact ⟨new,result,ran.symm.trans done,(spec new).mpr preserves,
      evidence (captured ok).1 (statsFree good) done⟩
  · exact fun _ _ _ _ _ _ _ => resume

/-- Two different scheduled tasks update a common mutex. The second
    callback necessarily starts with the value published by the first.
    Only the two local dispatch equalities are needed from the rest of
    the scheduler. Either task can be taken first. -/
theorem sequence {s' : Frame} {k' : K} {q' : Request} {j u : Nat} {a a' : Q}
    (left : capture p stmt s = some q) (right : capture p stmt s' = some q')
    (same : q'.id = q.id) (different : j ≠ i) (bound : j < r.tasks.next)
    (first : r.tasks.read i = some (.live t a)) (second : r.tasks.read j = some (.live u a'))
    (issue : m.dispatch a = request model p b n stmt s k)
    (issue' : m.dispatch a' = request model p b n stmt s' k')
    (found : r.cells.read q.id = some ⟨.mutex,2,old⟩)
    (done : run p b n q old = .ok (new,result)) :
    let mid := publish r i t s k q.id new
    let last := commit mid j u s' k' q'.id (run p b n q' new)
    Tasks.Step m (.running r) (.running mid) ∧
    Tasks.Step m (.running mid) last ∧
    Tasks.Reachable m (.running r) last := by
  have ran : Tasks.Fire m r i t (request model p b n stmt s k)
      (.running (publish r i t s k q.id new)) := by
    rw [fire left found,done]
    rfl
  have still := ran.frame different bound second
  rw [← issue] at ran
  have cell : (publish r i t s k q.id new).cells.read q'.id = some ⟨.mutex,2,new⟩ := by
    rw [same]; exact contents
  have next := (fire (m := m) (model := model) (b := b) (n := n)
    (i := j) (t := u) (k := k') right cell).mpr rfl
  rw [← issue'] at next
  exact ⟨.schedule first ran,.schedule still next,.step (.step .refl (.schedule first ran)) (.schedule still next)⟩

end Makoto.S1.EchoLock
