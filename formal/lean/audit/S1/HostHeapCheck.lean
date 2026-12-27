import HostHeapQuiet

/-! Executable checks for paths up to a host call. The observation
    and dummy host reply cannot justify a reached host operation.
    Check both outcomes at every reached allocation site. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

abbrev Test (C : Type) := Raw.Config C → State → Raw.Full.Value → Bool
abbrev Rest (C : Type) := Raw.Config C → State → Bool

def holds (test : Test C) : Goal C := fun c s v => test c s v = true

def next (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (limit : Bool) (test : Test C) (later : Rest C) (c : Raw.Config C) : X Change → Bool
  | .error why => decide (why = .limit) && limit
  | .ok d =>
    let e := Raw.step cur p b d.advice c
    Calls.shape p d.data.calls &&
      match e.status,d.result with
      | .running,none => later e.state d.data
      | .returned,some v => Calls.finish p d.data.calls v && test e.state d.data v
      | _,_ => false

def check (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (limit : Bool) (test : Test C) : Nat → Rest C
  | 0 => fun _ _ => limit
  | n+1 => fun c s =>
    if spent cur b c then limit else
    if atTop cur (Machine.marked p) c.live.stack then false else
    let one := fun bit => next cur p b limit test (check cur p f obs b limit test n) c
      (select (operation cur p f s c.live.stack) bit (fallback obs))
    one false && (!atTop cur (heap p) c.live.stack || one true)

variable {s : State} {test : Test C} {limit : Bool} {d : X Change}

theorem nextOk {later : Rest C} {K : Continue C}
    (ih : ∀ c s, later c s = true → K c s)
    (ok : next cur p b limit test later c d = true) :
    follow cur p b limit (holds test) K c d := by
  cases d with
  | error => simpa [next,follow] using ok
  | ok v =>
    simp only [next,Bool.and_eq_true] at ok
    simp only [follow]
    refine ⟨ok.1,?_⟩
    cases st : (Raw.step cur p b v.advice c).status <;> cases ret : v.result <;>
      simp only [st,ret,Bool.and_eq_true] at ok <;>
      first | exact ok.2 | exact ih _ _ ok.2 | exact False.elim (Bool.false_ne_true ok.2)

theorem checked (ok : check cur p f obs b limit test n c s = true) :
    generate cur p f obs b limit (holds test) n c s := by
  induction n generalizing c s with
  | zero => exact ok
  | succ n ih =>
    rw [check] at ok
    rw [generate,step]
    cases room : spent cur b c <;> simp only [room,ite_true,Bool.false_eq_true,ite_false] at ok ⊢
    case true => exact ok
    cases quiet : atTop cur (Machine.marked p) c.live.stack <;>
      simp only [quiet,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
    intro bit x
    rw [quietStep (y := fallback obs) quiet]
    apply nextOk (fun c s => ih (c := c) (s := s))
    cases tag : atTop cur (heap p) c.live.stack <;> cases bit <;>
      simp only [tag,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,Bool.true_and,
        Bool.false_and] at ok ⊢ <;> first | exact ok.1 | exact ok.2

abbrev Policy := Schema.Program → Func → Test Raw.Window

def program (p : Schema.Program) (a : Input) (obs : Obs) (limit : Bool) (policy : Policy) : Bool :=
  decide (0 < a.budget.depth) &&
    match p.fns[a.fid]?,Raw.beginAt Raw.machine p a.fid with
    | some f,some z =>
      match Calls.prepare p f a.args with
      | some store => check Raw.machine p f obs a.budget limit (policy p f) a.fuel z (boot a f store)
      | none => false
    | _,_ => false

def verify (bs : List UInt8) (a : Input) (obs : Obs) (limit : Bool) (policy : Policy) :=
  (Raw.decodeAll bs).any fun p => program p a obs limit policy

theorem sound {bs : List UInt8} {a : Input} {policy : Policy}
    (ok : verify bs a obs limit policy = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      satisfies p a obs limit (fun p f => holds (policy p f)) := by
  unfold verify at ok
  cases read : Raw.decodeAll bs with
  | none => rw [read] at ok; contradiction
  | some p =>
    rw [read] at ok
    simp only [Option.any_some,program,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨p,fromBytes read ⟨ok.1,?_⟩⟩
    have run := ok.2
    split at run <;> try contradiction
    rename_i f z idx first
    split at run <;> try contradiction
    rename_i store prepared
    exact ⟨f,z,store,idx,first,prepared,checked run⟩

#print axioms checked
#print axioms sound
end Makoto.S1.HostReserve.VC
