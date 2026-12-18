import FlowExec

namespace Makoto.S1.Bridge

structure Config where
  step : Nat := 1
  contractStep : Nat := 1
  minInput : Nat := 0
  maxSeed : Nat := 100
  bound : Nat := 100
  stop : Nat := 0
  threshold : Nat := 1
  argument : Option Nat := none
  reset : Nat := 0
  expected : Nat := 0

def Config.safe (c : Config) :=
  wf c.step ∧ wf c.stop ∧ wf c.threshold ∧ wf c.reset ∧
    ∀ k, c.argument = some k → wf k

def Config.arg (c : Config) (n : Int) : Int :=
  match c.argument with
  | none => n
  | some k => k

def prev (c : Config) : Proc :=
  ⟨"main::prev", [⟨.source "x" 0,false⟩, ⟨.temp 0,false⟩], 1,
    [.binary .gt (.reg 0) (.num c.minInput)],
    [.binary .eq .result (.binary .sub (.reg 0) (.num c.contractStep))],
    .seq (.binary 0 1 .sub (.reg 0) (.num c.step)) (.ret 1 (.reg 1)),none⟩

def callArg (c : Config) : Arg :=
  match c.argument with
  | none => .reg 1
  | some k => .num k

def iteration (c : Config) : Stmt :=
  .seq (.binary 3 3 .gt (.reg 1) (.num c.threshold))
    (.branch 4 (.reg 3)
      (.seq (.call 5 4 5 [callArg c]) (.put 6 1 (.reg 4)))
      (.put 7 1 (.num c.reset)))

def cycleStmt (c : Config) : Stmt :=
  .loop 1 (.binary 2 2 .gt (.reg 1) (.num c.stop)) (.reg 2)
    [.binary .le (.reg 1) (.num c.bound)] [.reg 1] (iteration c)

def drain (c : Config) : Proc :=
  ⟨"main::drain", [⟨.source "seed" 0,false⟩, ⟨.source "n" 0,false⟩,
    ⟨.temp 0,true⟩, ⟨.temp 1,true⟩, ⟨.temp 2,false⟩], 1,
    [.binary .le (.reg 0) (.num c.maxSeed)], [.binary .eq .result (.num c.expected)],
    .seq (.put 0 1 (.reg 0)) (.seq (cycleStmt c) (.ret 8 (.reg 1))),none⟩

def table (c : Config) : Table :=
  [.external,.external,.external,.external,.external,.proc (prev c),.proc (drain c),.entry]

structure Obligations (c : Config) : Prop where
  overflow : ∀ x : Int, wf x → x > c.minInput → wf (x - c.step)
  callee : ∀ x : Int, wf x → x > c.minInput → wf (x - c.step) →
    x - c.step = x - c.contractStep
  entry : ∀ x : Int, wf x → x ≤ c.maxSeed → x ≤ c.bound
  call : ∀ n : Int, wf n → n ≤ c.bound → n > c.stop → n > c.threshold →
    c.arg n > c.minInput
  taken : ∀ n v : Int, wf n → n ≤ c.bound → n > c.stop → n > c.threshold →
    wf v → v = c.arg n - c.contractStep → v ≤ c.bound ∧ v < n
  other : ∀ n : Int, wf n → n ≤ c.bound → n > c.stop → ¬ n > c.threshold →
    (c.reset : Int) ≤ c.bound ∧ (c.reset : Int) < n
  exit : ∀ n : Int, wf n → n ≤ c.bound → ¬ n > c.stop → n = c.expected

end Makoto.S1.Bridge
