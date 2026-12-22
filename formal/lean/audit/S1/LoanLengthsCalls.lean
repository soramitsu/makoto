import LoanLengthsProgram

/-! A split check for programs with nested calls. At a nominated command
the dynamic residual checks occupancy, slot suitability and literal order.
All length comparisons at these commands are stripped. The proof restores
them from the type table and the independent, static certificate phase.
Unnominated commands and the return predictor retain their usual checks. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Calls
open Sequence
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev TableAt := Nat → Option Ticket

def verifyOne (ts : Table) (f : Proc) (σ : Scope) (n : Nat) (cmd : Local) :
    Option Ticket → Bool
  | none => true
  | some t => (parse cmd).any fun x => (x.2.admit ts f σ n x.1 t).isSome

def runOne (ts : Table) (f : Proc) (s : Frame) (cmd : Local) :
    Option Ticket → Option Frame
  | none => advance ts f.slots f.formals s cmd
  | some _ => do
    let (p,op) ← parse cmd
    guard (occupied s p.root && op.space f (occupied s))
    return op.stage s

def check (ts : Table) (f : Proc) (table : TableAt) : Scope → Regions.Core.Locals → Bool
  | _,[] => true
  | σ,(n,cmd)::rest => verifyOne ts f σ n cmd (table n) &&
      check ts f table (σ.update cmd) rest

def run (ts : Table) (f : Proc) (table : TableAt) :
    Regions.Core.Locals → Frame → Option Frame
  | [],s => some s
  | (n,cmd)::rest,s => (runOne ts f s cmd (table n)).bind (run ts f table rest)

def finishScope (σ : Scope) (xs : Regions.Core.Locals) :=
  xs.foldl (fun acc action => acc.update action.2) σ

def sites (ts : Table) (f : Proc) (table : TableAt) : Scope → Block → Bool
  | σ,.done xs => check ts f table σ xs
  | σ,.call xs _ p tail => check ts f table σ xs &&
      sites ts f table ((finishScope σ xs).returned p) tail

def residual (d : Env) (i : Nat) (f : Proc) (table : TableAt) : Block → Frame → Prop
  | .done xs,s => (run d.types f table xs s).isSome = true
  | .call xs _ p rest,s =>
    ∃ saved child, run d.types f table xs s = some saved ∧
      d.lookup p.id = some child ∧ acceptsCall d i f child p saved = true ∧
      ∀ t, forecast d p saved = some t → residual d i f table rest t

def Certified (p : Schema.Program) (d : Env) (tickets : Oracle) :=
  ∀ i f, d.lookup i = some f → ∃ src, p.fns[i]? = some src ∧
    sites d.types f (tickets i) (scope src) (d.code i) = true

def Remaining (d : Env) (tickets : Oracle) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s →
    residual d i f (tickets i) (d.code i) s

variable {ts : Table} {f : Proc} {s t : Frame} {σ : Scope} {n i : Nat}
  {cmd : Local} {x : Option Ticket} {xs : Regions.Core.Locals} {table : TableAt}
  {d : Env} {b : Block} {initial : Frame} {post : Post (Option Frame) Value}
  {tickets : Oracle} {p : Schema.Program}

theorem one (typed : Valid ts f.slots s) (ok : verifyOne ts f σ n cmd x = true)
    (left : runOne ts f s cmd x = some t) :
    advance ts f.slots f.formals s cmd = some t := by
  cases x with
  | none => exact left
  | some ticket =>
    obtain ⟨⟨place,op⟩,found,go⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_,good,eq⟩ := Option.bind_eq_some_iff.mp go
    cases eq
    simp only [guard] at good
    split at good <;> try contradiction
    rename_i tests
    obtain ⟨live,vacant⟩ := Bool.and_eq_true_iff.mp tests
    rw [verifyOne,found] at ok
    change (op.admit ts f σ n place ticket).isSome = true at ok
    obtain ⟨⟨⟩,receipt⟩ := Option.isSome_iff_exists.mp ok
    rw [parsed found]
    exact staged receipt typed live vacant

theorem scannedAll (typed : Valid ts f.slots s) (ok : check ts f table σ xs = true)
    (left : run ts f table xs s = some t) :
    scan ts f.slots f.formals xs s = some t := by
  induction xs generalizing σ s with
  | nil => exact left
  | cons x rest ih =>
    obtain ⟨n,cmd⟩ := x
    obtain ⟨here,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,now,later⟩ := Option.bind_eq_some_iff.mp left
    have actual := one typed here now
    rw [scan,actual,Option.bind_some]
    exact ih (step typed actual ⟨0,n⟩).2.1 next later

theorem blocks (typed : Valid d.types f.slots s)
    (ok : sites d.types f table σ b = true)
    (left : residual d i f table b s)
    (complete : ∀ t, Valid d.types f.slots t → Returns f.formals s t →
      Steps d i f b s t → post (some t) (.ret .unit)) :
    wp (Sequence.program d) (i,some initial) (generate i b) post (some s) := by
  induction b generalizing σ s with
  | done xs =>
    obtain ⟨_,seen⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨ran,v,k⟩ := scanned typed (scannedAll typed ok seen) i
    exact wpLocals ran (complete _ v k.returns (.done ran))
  | call xs site plan rest ih =>
    obtain ⟨head,later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨saved,child,before,target,allowed,tail⟩ := left
    obtain ⟨ran,v,k⟩ := scanned typed (scannedAll typed head before) i
    obtain ⟨small,bindings,protect,forms,entry⟩ := prepared v allowed
    rw [generate]
    apply wpLocals ran
    apply Sequence.wpCall target small bindings.bindings.1 entry
    intro out final
    obtain ⟨u,after,preserved,res⟩ :=
      respond bindings v protect final.typed (final.returns.reindex forms)
    refine ⟨u,res.orders _ (.refl _),ih after later (tail u (predicted target final res)) ?_⟩
    intro endFrame valid kept walked
    exact complete endFrame valid ((k.returns.trans preserved).trans kept)
      (.call ran target small bindings entry final.steps res walked)

theorem entire (ok : Certified p d tickets) (left : Remaining d tickets) :
    Sequence.Entire d := by
  have goals : AllGoals (Sequence.program d) := by
    intro i state pre
    cases target : d.lookup i with
    | none => simp [Sequence.program,target,missing] at pre
    | some f =>
      rw [Sequence.link target] at pre ⊢
      obtain ⟨s,rfl,start⟩ := pre
      obtain ⟨_,_,checked⟩ := ok i f target
      apply blocks start.valid checked (left _ _ target s start)
      exact fun t valid kept steps => ⟨s,t,rfl,rfl,rfl,valid,kept,steps⟩
  exact ⟨goals,Makoto.S1.sound goals,fun _ _ seen _ => Sequence.conclude goals seen⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.Calls
