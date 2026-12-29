import HostCellAfterProgram

/-! Lower bounds on the charged steps to any normal return. Look
    through control transfers, including zero-cost block exits, and
    keep both outcomes of each branch. Unsupported code and a short
    search both fail closed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


abbrev Tail := Spine Raw.Window
abbrev Cost := Nat → Tail → Bool

def inspect (p : Schema.Program) (next : Cost) (need : Nat) (stmt : Stmt) (tail : Tail) : Bool :=
  match stmt.kind with
  | .Let .. | .Assign .. | .BoundsCheck .. => next need tail
  | .Call _ (.Fn i) _ _ => (p.fns[i]?).any (fun f => f.body.isNone) && next need tail
  | .If _ yes no => next need (.block ⟨yes,0⟩ :: tail) && next need (.block ⟨no,0⟩ :: tail)
  | .While head test inv dec body _ =>
    next need (.loop ⟨stmt.site,head,test,inv,dec,body⟩ .top true :: tail)
  | .Return _ => need == 0
  | _ => false

def check (p : Schema.Program) (next : Cost) (need : Nat) : Tail → Bool
  | [] => false
  | .block win :: tail =>
    match Raw.machine.fetch win with
    | some (stmt,x) => inspect p next need stmt (.block x :: tail)
    | none => next (need+1) tail
  | .loop l .top _ :: tail => next need (.block ⟨l.head,0⟩ :: .loop l .head false :: tail)
  | .loop l .head _ :: tail =>
    next (need+1) (.block ⟨l.body,0⟩ :: .loop l .body false :: tail) && next (need+1) tail
  | .loop l .body _ :: tail => next (need+1) (.loop l .top false :: tail)

def cert (p : Schema.Program) : Nat → Cost
  | 0 => fun n _ => n == 0
  | fuel+1 => fun n k => match n with
    | 0 => true
    | need+1 => check p (cert p fuel) need k

variable {p : Schema.Program} {next : Cost} {a : Advice} {c : Config Raw.Window}
  {need : Nat} {b : Raw.Budget} {stmt : Stmt} {tail : Tail}

def Advance (next : Cost) (need : Nat) (c z : Config Raw.Window) : Prop :=
  c.saved = z.saved ∧ next need z.live.stack = true

private theorem inspectStep (ok : inspect p next need stmt c.live.stack = true)
    (go : (Raw.act Raw.machine b c (Raw.plan p a stmt)).status = .running) :
    need = 0 ∨ Advance next need c (Raw.act Raw.machine b c (Raw.plan p a stmt)).state := by
  obtain ⟨kind,site,loc⟩ := stmt
  cases kind <;> simp only [Raw.plan,inspect] at ok go ⊢ <;> try contradiction
  case Return => exact .inl (beq_iff_eq.mp ok)
  case If =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    cases failed : a.failed <;> simp only [failed,Bool.false_eq_true,if_false,if_true] at go ⊢
    · split <;> first | exact .inr ⟨rfl,yes⟩ | exact .inr ⟨rfl,no⟩
    · contradiction
  case Call callee =>
    simp only [Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨f,slot,body⟩,tail⟩ := ok
    simp only [Raw.invoke,slot,body] at go ⊢
    cases failed : a.failed <;> cases switches : a.switches <;>
      simp only [failed,switches,Bool.false_eq_true,if_false,if_true] at go ⊢ <;> try contradiction
    exact .inr ⟨rfl,tail⟩
  case While => exact .inr ⟨rfl,ok⟩
  all_goals
    simp only [Raw.atom] at go ⊢
    repeat' (split <;> rename_i eq <;> simp only [eq,if_true] at go <;> try contradiction)
    exact .inr ⟨rfl,ok⟩

def Step (next : Cost) (need : Nat) (c z : Config Raw.Window) :=
  (z.ticks = c.ticks ∧ Advance next (need+1) c z) ∨
  (z.ticks = c.ticks + 1 ∧ (need = 0 ∨ Advance next need c z))

theorem decrease (ok : check p next need c.live.stack = true)
    (go : (Raw.step Raw.machine p b a c).status = .running) :
    Step next need c (Raw.step Raw.machine p b a c).state := by
  simp only [Raw.step] at go ⊢
  cases top : c.live.stack with
  | nil => rw [top] at ok; contradiction
  | cons head tail =>
    rw [top] at ok go
    cases head with
    | block win =>
      simp only [Raw.dispatch,check] at ok go ⊢
      cases found : Raw.machine.fetch win with
      | none =>
        rw [found] at ok
        exact .inl ⟨rfl,rfl,ok⟩
      | some pair =>
        obtain ⟨stmt,x⟩ := pair
        rw [found] at go ok
        simp only [Raw.fetch] at go ⊢
        split
        · rename_i paused; rw [if_pos paused] at go; contradiction
        · rename_i paid; rw [if_neg paid] at go
          split
          · rename_i over; rw [if_pos over] at go; contradiction
          · rename_i room; rw [if_neg room] at go
            exact .inr ⟨(Raw.actionCost ..).2,inspectStep ok go⟩
    | loop l phase first =>
      cases phase
      · simp only [Raw.dispatch,Raw.phaseStep] at go ⊢
        split
        · rename_i over; rw [if_pos over] at go; contradiction
        · exact .inr ⟨rfl,.inr ⟨rfl,ok⟩⟩
      · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
        simp only [Raw.dispatch,Raw.phaseStep] at go ⊢
        split
        · rename_i failed; rw [if_pos failed] at go; contradiction
        · split
          · exact .inl ⟨rfl,rfl,yes⟩
          · exact .inl ⟨rfl,rfl,no⟩
      · exact .inl ⟨rfl,rfl,ok⟩

#print axioms decrease
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
