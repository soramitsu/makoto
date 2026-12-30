import HostCellOptionPaths

/-! Read the two concrete switches and their trailing moves.
    Prove necessity as well as sufficiency of each step count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}

def scan (k : Tasks.Kind) (code : Raw.Block) (pc : Nat) : Bool :=
  match k,code[pc]?,code[pc+1]? with
  | .mutex,some ⟨.Switch (.Move 9)
      [⟨.Bind 1 [some 11],[⟨.Let 10 (.Use (.Move 11)),15,_⟩]⟩,
       ⟨.None,[⟨.Return (some (.Const (.Int "2" .U8))),16,_⟩]⟩],14,_⟩,
      some ⟨.Let 12 (.Use (.Move 10)),17,_⟩ => true
  | .atomic,some ⟨.Switch (.Move 14)
      [⟨.Bind 1 [some 16],[⟨.Let 15 (.Use (.Move 16)),21,_⟩]⟩,
       ⟨.None,[⟨.Drop ⟨12,[]⟩,22,_⟩,⟨.Return (some (.Const (.Int "2" .U8))),23,_⟩]⟩],20,_⟩,
      some ⟨.Let 17 (.Use (.Move 15)),24,_⟩ => true
  | _,_,_ => false

theorem scanned (ok : scan k code pc = true) :
    ∃ a d r loc last, Layout k code pc a d r loc last := by
  cases k <;> unfold scan at ok <;> split at ok <;> try contradiction
  · rename_i a r loc last _eq test finish
    exact ⟨a,r,r,loc,last,test,finish⟩
  · rename_i a d r loc last _eq test finish
    exact ⟨a,d,r,loc,last,test,finish⟩

theorem grantIff (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (check : scan k code pc = true) :
    (unwrapPath p b u k true).isSome = true ↔ n+3 ≤ b.steps := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun paid => ⟨_,grant ok ctrl sites paid⟩⟩
  rintro ⟨v,run⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,room,_⟩ := grantCursor run
  rw [ctrl] at room
  exact room

theorem refusalIff (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (check : scan k code pc = true) :
    (unwrapPath p b u k false).isSome = true ↔ n+denialCost k ≤ b.steps := by
  obtain ⟨_,_,_,_,_,sites⟩ := scanned check
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun paid => ⟨_,refuse ok ctrl sites paid⟩⟩
  rintro ⟨v,run⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,room,_⟩ := (deniedCursor run).2
  rw [ctrl] at room
  exact room

#print axioms scanned
#print axioms grantIff
#print axioms refusalIff
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
