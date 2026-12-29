import FrameDriver

/-! Backward interpretation of the two continuation stacks.
    Each suffix promises a successful run at every sufficient evaluator
    height. The counters in the obligations measure remaining resources. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Next := Slots → Nat → Prop
abbrev Return := Value → Slots → Nat → Prop

def resumes {P : Exit → Type} (g : Nat) (k : Next) (r : Return) : Receipt P → Prop
  | .normal t n _ => n ≤ g ∧ k t n
  | .returned v t n _ => n ≤ g ∧ r v t n

def computes {P : Exit → Type} (offset gas : Nat) (run : Nat → Option (Receipt P))
    (k : Next) (r : Return) : Prop :=
  ∀ height, 2*gas + offset ≤ height → ∃ ticket, run height = some ticket ∧ resumes gas k r ticket

def blocks (p : Program) (depth : Nat) (code : List TStmt)
    (k : Next) (r : Return) (s : Slots) (g : Nat) : Prop :=
  computes 1 g (fun height => RuntimeMachine.block p height depth g code s) k r

def loops (p : Program) (depth : Nat) (h : List TStmt) (o : TOp) (b : List TStmt)
    (k : Next) (r : Return) (s : Slots) (g : Nat) : Prop :=
  computes 1 g (fun height => RuntimeMachine.loop p height depth g h o b s) k r

def acts (p : Program) (depth : Nat) (a : TStmt)
    (k : Next) (r : Return) (s : Slots) (g : Nat) : Prop :=
  computes 2 g (fun height => RuntimeMachine.action p height depth g a s) k r

def heads (p : Program) (depth : Nat) (h : List TStmt) (o : TOp) (b : List TStmt)
    (k : Next) (r : Return) (s : Slots) (g : Nat) : Prop :=
  (o.typed (read s) = some (.flag false) ∧ k s g) ∨
  (o.typed (read s) = some (.flag true) ∧
    blocks p depth b (loops p depth h o b k r) r s g)

def conts (p : Program) (depth : Nat) (r : Return) : List Cont → Next
  | [] => fun _ _ => False
  | .block code :: k => blocks p depth code (conts p depth r k) r
  | .top h o b :: k | .body h o b :: k => loops p depth h o b (conts p depth r k) r
  | .head h o b :: k => heads p depth h o b (conts p depth r k) r

def callers (p : Program) (depth : Nat) (r : Return) : List Caller → Return
  | [] => r
  | f :: stack => fun v finals g =>
      ∃ post next, restore finals 0 f.slots f.args = some post ∧
        put post f.dst v = some next ∧
        conts p (depth - (stack.length+1)) (callers p depth r stack) f.conts next g

def realizes (p : Program) (steps depth : Nat) (r : Return) : State → Prop
  | .live n stack s k =>
    conts p (depth - (stack.length+1)) (callers p depth r stack) k s (steps-n)
  | .done n stack finals v => callers p depth r stack v finals (steps-n)

variable {p : Program} {depth g : Nat} {k : Next} {r : Return} {s t : Slots}
    {a : TStmt} {rest h b : List TStmt} {o : TOp}

theorem empty (post : k s g) : blocks p depth [] k r s g := by
  intro height enough
  cases height with
  | zero => omega
  | succ n => exact ⟨.normal _ _ .empty, by simp only [block], Nat.le_refl _, post⟩

theorem ticked (n : Nat) : tick (n+1) = some n := by
  simp [tick,RuntimeEntry.step]

theorem cons (post : acts p depth a (blocks p depth rest k r) r s g) :
    blocks p depth (a::rest) k r s (g+1) := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    obtain ⟨receipt,evaluated,after⟩ := post n (by omega)
    cases receipt with
    | returned v t m ran =>
      obtain ⟨bound,done⟩ := after
      refine ⟨.returned v t m (.early ran), ?_, by omega, done⟩
      simp only [block,ticked]
      simp [evaluated]
    | normal t m ran =>
      obtain ⟨bound,later⟩ := after
      obtain ⟨tail,executed,final⟩ := later n (by omega)
      cases tail with
      | normal u j path =>
        obtain ⟨endBound,done⟩ := final
        refine ⟨.normal u j (.next ran path), ?_, by omega, done⟩
        simp only [block,ticked]
        simp [evaluated,executed]
      | returned v u j path =>
        obtain ⟨endBound,done⟩ := final
        refine ⟨.returned v u j (.next ran path), ?_, by omega, done⟩
        simp only [block,ticked]
        simp [evaluated,executed]

end NativeProof.Frames
