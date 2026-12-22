import OpenCoreTransition

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/-- The program is indexed by the argument vector, not by an execution,
receipt, fuel bound or proof. All table positions are retained. -/
abbrev Result := Option Int

def start (f : Schema.Func) (raw : List Schema.Stmt) (args : List Int) : Config :=
  ⟨[.block f raw],initial args⟩

inductive Begins (p : Schema.Program) (i : Nat) (args : List Int) : Config → Prop where
  | main {f raw} : args = [] → p.entry = some i → p.fns[i]? = some f → f.body = some raw →
      MixedEntry.UnitReturn raw → Begins p i args (start f raw.dropLast [])
  | procedure {f b} : 5 ≤ i → p.entry ≠ some i → p.fns[i]? = some f →
      body f = some b → Admitted f b args → Begins p i args (start f b.stmts args)

def result (p : Schema.Program) (i : Nat) (c : Config) : Result :=
  if p.entry = some i then none else do
    let f ← p.fns[i]?
    let b ← body f
    eval c.frame none b.result

def Satisfies (p : Schema.Program) (i : Nat) (args : List Int) (u : State) : Result → Prop
  | none => args = [] ∧ p.entry = some i ∧ ∃ f, p.fns[i]? = some f ∧ Frame f u
  | some x => 5 ≤ i ∧ p.entry ≠ some i ∧
      ∃ f b, p.fns[i]? = some f ∧ body f = some b ∧ Admitted f b args ∧ Calls.Answer f b args u x

def Post (p : Schema.Program) (i : Nat) (args : List Int) (c : Config) (r : Result) :=
  c.stack = [] ∧ r = result p i c ∧ Satisfies p i args c.frame r

def Ready (p : Schema.Program) (i : Nat) (args : List Int) (c : Config) :=
  ∃ u n, Finishes p u c n ∧ Post p i args ⟨[],u⟩ (result p i ⟨[],u⟩)

def round (p : Schema.Program) (i : Nat) : Code Config Result :=
  .branch (fun c => c.stack.isEmpty) (.ret (result p i)) (.act (instruction p))

def execute (p : Schema.Program) (i : Nat) (args : List Int) : Code Config Result :=
  .loop (Ready p i args) (order p) (round p i)

def method (p : Schema.Program) (args : List Int) (i : Nat) : Function Config Result :=
  ⟨execute p i args,Begins p i args,fun _ => Post p i args,true⟩

def translate (p : Schema.Program) (args : List Int) : Program Config Result where
  lookup := method p args
  order := measureOrder fun _ => 0

variable {p : Schema.Program} {i : Nat} {args : List Int} {c : Config}

/-- One step is safe at every nonterminal loop head. The order proof
also covers a step discarding the last item of work. -/
theorem advance (inv : Ready p i args c) (work : c.stack.isEmpty = false) :
    (∃ d, Edge p c d) ∧ ∀ d, Edge p c d → Ready p i args d ∧ Shorter p d c := by
  obtain ⟨u,n,h,q⟩ := inv
  cases h with
  | halted => contradiction
  | @next s e d k actual valid rest =>
    refine ⟨⟨d,e,actual,valid⟩,?_⟩
    rintro t ⟨l,edge,_⟩
    cases (Prod.mk.inj (Option.some.inj (actual.symm.trans edge))).2
    exact ⟨⟨u,k,rest,q⟩,⟨e,actual⟩,u,k,rest⟩

theorem finish (inv : Ready p i args c) (empty : c.stack.isEmpty = true) :
    Post p i args c (result p i c) := by
  obtain ⟨u,n,h,q⟩ := inv
  cases h with
  | halted => exact q
  | next edge _ _ => exact absurd (enabled edge) (by simp [empty])

theorem preserve (inv : Ready p i args c) :
    wp (translate p args) (i,c) (execute p i args) (returns (method p args i) c) c := by
  refine ⟨inv,?_⟩
  intro before good
  constructor
  · intro done
    exact finish good done
  · intro work
    obtain ⟨possible,after⟩ := advance good work
    exact ⟨possible,fun t edge => ⟨(after t edge).1,fun _ => (after t edge).2⟩⟩

#print axioms advance
#print axioms finish
#print axioms preserve
end Makoto.S1.CoreVC.Native.OpenCore
