import WindowsPrefixEffect

/-! Replay the control cursor with the recorded advice to count the
    reads of a successful drive. Only those observations determine
    the final store, return value, control state and advice. Input in
    each new history frame is supplied by the corresponding execution. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def reads (p : Schema.Program) (b : Raw.Budget) : Raw.Config Raw.Window → List Raw.Advice → Nat
  | _,[] => 0
  | cfg,a::xs => debit p cfg.live.stack + reads p b (Raw.step Raw.machine p b a cfg).state xs

def startReads (p : Schema.Program) (fid : Nat) (b : Raw.Budget) (w : Calls.Good) : Nat :=
  match Raw.beginAt Raw.machine p fid with
  | some cfg => reads p b cfg w.choices
  | none => 0

def replace (w : Calls.Good) (i : Calls.Oracle) (h : List Calls.State) : Calls.Good :=
  {w with memory := {w.memory with input := i}, history := h}

variable {p : Schema.Program} {f : Func} {s : Calls.State} {cfg : Raw.Config Raw.Window}
    {b : Raw.Budget} {fuel : Nat} {w : Calls.Good}

theorem consumed {k : Raw.Spine Raw.Window} {d : Calls.Change}
    (ok : effectAt Raw.machine Calls.engine p f s k = .ok d) :
    d.data.input = drop (debit p k) s.input := by
  have eq := effectInput (v := s.input) ok (fun _ _ => rfl)
  have same := ok.symm.trans eq
  exact congrArg (fun e => e.data.input) (Except.ok.inj same)

theorem driveInput
    (ok : Raw.Full.drive Raw.machine Calls.engine p f b fuel cfg s = .success w)
    {i : Calls.Oracle} (same : Agree (reads p b cfg w.choices) s.input i) :
    w.memory.input = drop (reads p b cfg w.choices) s.input ∧
    ∃ h, Raw.Full.drive Raw.machine Calls.engine p f b fuel cfg {s with input := i} =
      .success (replace w (drop (reads p b cfg w.choices) i) h) := by
  induction fuel generalizing cfg s w i with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rename_i room
    split at ok <;> try contradiction
    rename_i d effect
    have spent := consumed effect
    let count := debit p cfg.live.stack
    let alt := Bounded.changed (drop count i) d
    split at ok <;> try contradiction
    rename_i shape
    have good : Calls.engine.shape p f alt.data = true := shape
    split at ok <;> try contradiction
    · rename_i status none
      cases rest : Raw.Full.drive Raw.machine Calls.engine p f b n
          (Raw.step Raw.machine p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        simp only [reads] at same ⊢
        have shift := effectInput effect (same.mono (Nat.le_add_right _ _))
        have tail := agree_drop same
        rw [← spent] at tail
        obtain ⟨used,h,next⟩ := ih rest tail
        rw [spent,drop_comp] at used
        refine ⟨used,alt.data :: h,?_⟩
        simp only [if_neg room,shift,show Calls.engine.shape p f
          (Bounded.changed (drop (debit p cfg.live.stack) i) d).data = true from good,if_true]
        simp only [Bounded.changed,Bounded.replace,status,none,next,drop_comp]
        rfl
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i accepted
      cases ok
      simp only [reads,Nat.add_zero] at same ⊢
      have shift := effectInput effect same
      have fin : Calls.engine.finish p f alt.data v = true := accepted
      refine ⟨spent,[alt.data],?_⟩
      simp only [if_neg room,shift]
      change (if Calls.engine.shape p f alt.data then _ else _) = _
      simp only [good,if_true]
      simp only [Bounded.changed,Bounded.replace,status,val]
      change (if Calls.engine.finish p f alt.data v then _ else _) = _
      rw [if_pos fin]
      rfl

theorem enterInput {fid : Nat} {args : List Raw.Full.Value} {old : Calls.Oracle}
    (ok : Calls.enter p fid args b fuel old = .success w)
    {i : Calls.Oracle} (same : Agree (startReads p fid b w) old i) :
    w.memory.input = drop (startReads p fid b w) old ∧
    ∃ h, Calls.enter p fid args b fuel i = .success (replace w (drop (startReads p fid b w) i) h) := by
  unfold Calls.enter at ok ⊢
  split at ok <;> try contradiction
  rename_i deep
  rw [if_neg deep]
  split at ok <;> try contradiction
  rename_i f cfg fn init
  split at ok <;> try contradiction
  rename_i store prep
  simp only [startReads,init] at same ⊢
  exact driveInput ok same

#print axioms consumed
#print axioms driveInput
#print axioms enterInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
