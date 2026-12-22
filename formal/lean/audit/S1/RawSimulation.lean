import RawStep

/-! Quotient the entire interpreter stack by already consumed block prefixes.
    Every observation, including a failure or suspended call, commutes with
    this erasure. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {C : Type} (cur : Cursor C)

def eraseCont : Cont C → Cont Block
  | .block c => .block (cur.rest c)
  | .loop l ph f => .loop l ph f

def eraseFrame (f : Frame C) : Frame Block :=
  ⟨f.fid,f.stack.map (eraseCont cur),f.waited,f.unlock⟩

def erase (s : Config C) : Config Block :=
  ⟨eraseFrame cur s.live,s.saved.map (eraseFrame cur),s.ticks⟩

def observe (e : Event C) : Event Block :=
  ⟨e.mark,e.status,erase cur e.state⟩

theorem eraseStart (fid : Nat) (body : Block) (lock : Bool) :
    eraseFrame cur (start cur fid body lock) = start source fid body lock := by
  simp [eraseFrame,start,eraseCont,cur.init,source]

theorem initial (p : Program) (fid : Nat) :
    (beginAt cur p fid).map (erase cur) = beginAt source p fid := by
  unfold beginAt
  cases p.fns[fid]? with
  | none => rfl
  | some f =>
    cases h : f.body with
    | none => simp [h]
    | some b => simp [h,erase,eraseStart]

def result : Except Trap (Spine C) → Except Trap (Spine Block)
  | .error e => .error e
  | .ok k => .ok (k.map (eraseCont cur))

theorem exits (leave : Bool) (d : Nat) (k : Spine C) :
    unwind leave d (k.map (eraseCont cur)) = result cur (unwind leave d k) := by
  induction k generalizing d with
  | nil => rfl
  | cons x k ih =>
    cases x with
    | block _ => exact ih d
    | loop l ph first =>
      cases d with
      | succ d => exact ih d
      | zero => cases ph <;> cases leave <;> rfl

theorem actions (b : Budget) (s : Config C) (op : Op) :
    observe cur (act cur b s op) = act source b (erase cur s) op := by
  cases op with
  | jump d leave =>
    simp only [act,show (erase cur s).live.stack = s.live.stack.map (eraseCont cur) from rfl,exits]
    cases unwind leave d s.live.stack <;> rfl
  | call i lock fold body =>
    simp only [act,show (erase cur s).saved.length = s.saved.length by simp [erase]]
    split
    · rfl
    · simp [observe,erase,eraseStart]
  | ret =>
    simp only [act,show (erase cur s).saved = s.saved.map (eraseFrame cur) from rfl]
    cases s.saved <;> rfl
  | enter body =>
    simp [act,moving,Config.set,observe,erase,eraseFrame,eraseCont,cur.init,source]
  | _ => rfl

theorem fetched (p : Program) (b : Budget) (a : Advice) (s : Config C) (k : Spine C)
    (choice : Option (Stmt × C)) :
    observe cur (fetch cur p b a s k choice) =
    fetch source p b a (erase cur s) (k.map (eraseCont cur))
      (choice.map fun (x,y) => (x,cur.rest y)) := by
  cases choice with
  | none => rfl
  | some pair =>
    obtain ⟨x,next⟩ := pair
    simp only [fetch,Option.map_some,show (erase cur s).live.waited = s.live.waited from rfl,
      show (erase cur s).ticks = s.ticks from rfl]
    split
    · rfl
    · split
      · rfl
      · rw [actions]
        rfl

theorem phases (b : Budget) (a : Advice) (s : Config C) (k : Spine C) (l : Loop) (ph : Phase) :
    observe cur (phaseStep cur b a s k l ph) =
      phaseStep source b a (erase cur s) (k.map (eraseCont cur)) l ph := by
  cases ph <;> simp only [phaseStep,show (erase cur s).ticks = s.ticks from rfl] <;>
    (repeat' split) <;>
    first | rfl | simp [moving,Config.set,observe,erase,eraseFrame,eraseCont,cur.init,source]

theorem dispatches (p : Program) (b : Budget) (a : Advice) (s : Config C) (k : Spine C) :
    observe cur (dispatch cur p b a s k) =
      dispatch source p b a (erase cur s) (k.map (eraseCont cur)) := by
  cases k with
  | nil => rfl
  | cons x k =>
    cases x with
    | loop l ph f => exact phases cur b a s k l ph
    | block c =>
      have eq := fetched cur p b a s k (cur.fetch c)
      rw [cur.current] at eq
      exact eq

theorem simulation (p : Program) (b : Budget) (a : Advice) (s : Config C) :
    observe cur (step cur p b a s) = step source p b a (erase cur s) :=
  dispatches cur p b a s s.live.stack

#print axioms initial
#print axioms exits
#print axioms actions
#print axioms simulation
end Makoto.S1.Raw
