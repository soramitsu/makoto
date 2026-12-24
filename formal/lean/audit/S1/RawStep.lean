import RawControl

namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Window where
  body : Block
  pc : Nat

def uncons : Block → Option (Stmt × Block)
  | [] => none
  | h :: t => some (h,t)

structure Cursor (C : Type) where
  start : Block → C
  fetch : C → Option (Stmt × C)
  rest : C → Block
  init : ∀ b, rest (start b) = b
  current : ∀ c, (fetch c).map (fun (s,t) => (s,rest t)) = uncons (rest c)

def source : Cursor Block :=
  ⟨id,uncons,id,fun _ => rfl,fun c => by cases c <;> rfl⟩

def advance (w : Window) : Option (Stmt × Window) :=
  w.body[w.pc]?.map fun s => (s,{w with pc := w.pc+1})

theorem fetchWindow (w : Window) :
    (advance w).map (fun (s,t) => (s,t.body.drop t.pc)) = uncons (w.body.drop w.pc) := by
  unfold advance
  by_cases pos : w.pc < w.body.length
  · rw [List.drop_eq_getElem_cons pos]
    simp [pos,uncons]
  · simp [List.drop_of_length_le (Nat.le_of_not_lt pos),pos,uncons]

def machine : Cursor Window :=
  ⟨fun b => ⟨b,0⟩,advance,fun w => w.body.drop w.pc,fun _ => rfl,fetchWindow⟩

variable {C : Type}

def start (cur : Cursor C) (fid : Nat) (body : Block) (unlock := false) : Frame C :=
  ⟨fid,[.block (cur.start body)],false,unlock⟩

def beginAt (cur : Cursor C) (p : Program) (fid : Nat) : Option (Config C) := do
  let f ← p.fns[fid]?
  return ⟨start cur fid (← f.body),[],0⟩

def Config.set (s : Config C) (k : Spine C) : Config C :=
  {s with live := {s.live with stack := k}}

def moving (m : Mark) (s : Config C) (k : Spine C) : Event C := ⟨m,.running,s.set k⟩
def stop (why : Trap) (s : Config C) : Event C := ⟨.fail,.abort why,s⟩

def act (cur : Cursor C) (b : Budget) (s : Config C) : Op → Event C
  | .next => ⟨.next,.running,s⟩
  | .fault why => stop why s
  | .enter code => moving .enter s (.block (cur.start code) :: s.live.stack)
  | .loop l => moving .loop s (.loop l .top true :: s.live.stack)
  | .switch => ⟨.yield,.switched,s⟩
  | .jump d leave =>
    match unwind leave d s.live.stack with
    | .ok k => moving (if leave then .brk else .cont) s k
    | .error why => ⟨if leave then .brk else .cont,.abort why,s⟩
  | .call fid lock fold code =>
    let mark := if fold then Mark.descend else .call
    if s.saved.length + 1 ≥ b.depth then ⟨mark,.abort .depth,s⟩
    else ⟨mark,.running,⟨start cur fid code lock,s.live::s.saved,s.ticks⟩⟩
  | .ret =>
    match s.saved with
    | [] => ⟨.ret,.returned,s⟩
    | caller :: more =>
      ⟨.ret,if s.live.unlock then .switched else .running,⟨caller,more,s.ticks⟩⟩

def fetch (cur : Cursor C) (p : Program) (b : Budget) (a : Advice)
    (s : Config C) (tail : Spine C) : Option (Stmt × C) → Event C
  | none => moving .pop s tail
  | some (stmt,next) =>
    if locking stmt && !s.live.waited && a.moreTasks then
      ⟨.wait,.switched,{s with live := {s.live with waited := true}}⟩
    else
      let t := {s with live := {s.live with stack := .block next :: tail, waited := false}, ticks := s.ticks+1}
      if t.ticks > b.steps then stop .steps t
      else act cur b t (plan p a stmt)

def phaseStep (cur : Cursor C) (b : Budget) (a : Advice)
    (s : Config C) (tail : Spine C) (l : Loop) : Phase → Event C
  | .top =>
    let t := {s with ticks := s.ticks+1}
    if t.ticks > b.steps then stop .steps t
    else moving .enter t (.block (cur.start l.head) :: .loop l .head false :: tail)
  | .head =>
    if a.failed then stop .leaf s else
    if a.condition then moving .enter s (.block (cur.start l.body) :: .loop l .body false :: tail)
    else moving .next s tail
  | .body => moving .next s (.loop l .top false :: tail)

def dispatch (cur : Cursor C) (p : Program) (b : Budget) (a : Advice)
    (s : Config C) : Spine C → Event C
  | [] => stop .missingReturn s
  | .block c :: k => fetch cur p b a s k (cur.fetch c)
  | .loop l phase _ :: k => phaseStep cur b a s k l phase

def step (cur : Cursor C) (p : Program) (b : Budget) (a : Advice) (s : Config C) : Event C :=
  dispatch cur p b a s s.live.stack

/-- A lock switch leaves PC, task steps and continuations untouched. On
    resumption the same instruction cannot switch at the pre-lock point. -/
theorem switchOnce (cur : Cursor C) (p : Program) (b : Budget) (a : Advice)
    (s : Config C) (c next : C) (stmt : Stmt) (k : Spine C)
    (atBlock : s.live.stack = .block c :: k) (found : cur.fetch c = some (stmt,next))
    (lock : locking stmt = true) (fresh : s.live.waited = false) (others : a.moreTasks = true) :
    step cur p b a s = ⟨.wait,.switched,{s with live := {s.live with waited := true}}⟩ ∧
      ∀ a', (step cur p b a' (step cur p b a s).state).mark ≠ .wait := by
  have first : step cur p b a s =
      ⟨.wait,.switched,{s with live := {s.live with waited := true}}⟩ := by
    simp [step,atBlock,dispatch,found,fetch,lock,fresh,others]
  refine ⟨first,fun a' => ?_⟩
  rw [first]
  simp [step,atBlock,dispatch,found,fetch]
  split
  · simp [stop]
  · cases plan p a' stmt <;> simp only [act,moving,stop] <;>
      (repeat' split) <;> simp

#print axioms fetchWindow
#print axioms switchOnce
end Makoto.S1.Raw
