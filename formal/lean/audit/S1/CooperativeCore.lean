import CooperativeNetwork

/-! Every task has its own complete stack, including suspended loops and
    lock-entry markers. Global ticks advance in the chosen task only. -/
namespace Makoto.S1.Cooperative.Network
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

structure System (C V : Type) where
  pool : Pool V
  stack : Nat → Option (Raw.Config C)

def initial (cur : Raw.Cursor C) (p : Program) (fid : Nat) (seed : Seed) : System C V :=
  ⟨{ seed }, fun i => if i = 1 then Raw.beginAt cur p fid else none⟩

def observe (cur : Raw.Cursor C) (s : System C V) : System Raw.Block V :=
  ⟨s.pool, fun i => (s.stack i).map (Raw.erase cur)⟩

theorem start (cur : Raw.Cursor C) (p : Program) (fid : Nat) (seed : Seed) :
    observe cur (initial cur p fid seed : System C V) = initial Raw.source p fid seed := by
  simp only [initial,observe]
  congr 1
  funext i
  split <;> simp [Raw.initial]

def command (cur : Raw.Cursor C) (p : Program) (x : Raw.Config C) :=
  match x.live.stack with
  | .block code :: _ => ((cur.fetch code).map fun (pair : Stmt × C) => decode p pair.1).getD .ordinary
  | _ => Op.ordinary

theorem sameCommand (cur : Raw.Cursor C) (p : Program) (x : Raw.Config C) :
    command cur p x = command Raw.source p (Raw.erase cur x) := by
  simp only [command,Raw.erase,Raw.eraseFrame]
  cases x.live.stack with
  | nil => rfl
  | cons hd tl =>
    cases hd with
    | loop => rfl
    | block code =>
      simp only [List.map_cons,Raw.eraseCont,Raw.source]
      rw [← cur.current code]
      cases cur.fetch code <;> rfl

def advise (s : Pool V) (a : Answer V) (op : Op) : Raw.Advice :=
  {a.localStep with moreTasks := !(liveOthers s).isEmpty, switches := switches op}

def stacks (cur : Raw.Cursor C) (p : Program) (s : System C V) (op : Op)
    (out : Pool V) (e : Raw.Event C) (i : Nat) : Option (Raw.Config C) :=
  if i = s.pool.current.id then
    if e.status = .returned then none else some e.state
  else match op with
  | .spawn fid =>
    if out.next ≠ s.pool.next ∧ i = s.pool.next then Raw.beginAt cur p fid else s.stack i
  | _ => s.stack i

theorem sameStacks (cur : Raw.Cursor C) (p : Program) (s : System C V) (op : Op)
    (out : Pool V) (e : Raw.Event C) :
    (fun i => (stacks cur p s op out e i).map (Raw.erase cur)) =
      stacks Raw.source p (observe cur s) op out (Raw.observe cur e) := by
  funext i
  cases op <;> simp only [stacks,observe,Raw.observe] <;>
    (repeat' split) <;> first | rfl | exact Raw.initial _ _ _

variable [DecidableEq V]

def commit (cur : Raw.Cursor C) (p : Program) (c : Codes V) (s : System C V)
    (a : Answer V) (op : Op) (e : Raw.Event C) : System C V :=
  let out := transit c {s.pool with spent := e.state.ticks} a op e.status e.mark
  ⟨out,stacks cur p s op out e⟩

theorem sameCommit (cur : Raw.Cursor C) (p : Program) (c : Codes V) (s : System C V)
    (a : Answer V) (op : Op) (e : Raw.Event C) :
    observe cur (commit cur p c s a op e) =
      commit Raw.source p c (observe cur s) a op (Raw.observe cur e) := by
  exact congrArg (System.mk _) (sameStacks cur p s op _ e)

def tick (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) : System C V :=
  match s.pool.stop with
  | .live =>
    match s.stack s.pool.current.id with
    | none => {s with pool := invalid s.pool}
    | some x =>
      let op := command cur p x
      let e := Raw.step cur p b (advise s.pool a op) {x with ticks := s.pool.spent}
      commit cur p c s a op e
  | _ => s

theorem simulation (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) :
    observe cur (tick cur p b c s a) =
      tick Raw.source p b c (observe cur s) a := by
  have eq : (observe cur s).pool = s.pool := rfl
  have access : (observe cur s).stack s.pool.current.id =
      (s.stack s.pool.current.id).map (Raw.erase cur) := rfl
  simp only [tick,eq,access]
  cases s.pool.stop <;> try rfl
  cases h : s.stack s.pool.current.id with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [sameCommit,Raw.simulation,sameCommand cur p x]
    rfl

def run (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V)) : System C V :=
  xs.foldl (tick cur p b c) s

/-- Full equality of observed systems after any finite interleaving.
    The advice stream gives data, never a thread selection or jump map. -/
theorem execution (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V)) :
    observe cur (run cur p b c s xs) = run Raw.source p b c (observe cur s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    change observe cur (run cur p b c (tick cur p b c s a) rest) =
      run Raw.source p b c (tick Raw.source p b c (observe cur s) a) rest
    rw [ih,simulation]

theorem fromEntry (p : Program) (b : Raw.Budget) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    observe Raw.machine (run Raw.machine p b c (initial Raw.machine p fid seed) xs) =
      run Raw.source p b c (initial Raw.source p fid seed) xs := by
  rw [execution,start]

/-- A terminal return, fault, deadlock or rejected transition cannot be
    revived by later data, including scheduler or wakeup activity. -/
theorem stopped (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V)) (halted : s.pool.stop ≠ .live) :
    run cur p b c s xs = s := by
  have hold : ∀ a, tick cur p b c s a = s := by
    intro a
    unfold tick
    cases h : s.pool.stop <;> first | rfl | exact False.elim (halted h)
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change run cur p b c (tick cur p b c s a) rest = s
    rw [hold,ih]

#print axioms start
#print axioms sameCommand
#print axioms sameStacks
#print axioms sameCommit
#print axioms simulation
#print axioms execution
#print axioms fromEntry
#print axioms stopped
end Makoto.S1.Cooperative.Network

