import HostHeapEntry

/-! Reduce the fanout at instructions which read neither stream.
    A box or vector operation uses at most two branches. A host
    instruction requires the full rule or a separate host proof. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

def atTop (cur : Raw.Cursor C) (test : StmtKind → Bool) : Raw.Spine C → Bool
  | .block x :: _ => match cur.fetch x with
    | none => false
    | some (stmt,_) => test stmt.kind
  | _ => false

def heap (p : Schema.Program) (k : StmtKind) := HostReserve.marked p k || HostBox.marked p k

def fallback (obs : Obs) : Machine.Choice obs :=
  fun site => Host.fallback obs site.call site.initial

variable {s : State} {x y : Machine.Choice obs} {bit : Bool}

private theorem plain (s : State) (e : X Calls.Change) (rs ts : Machine.Tape obs) :
    strip (HostBox.ordinary (attach s rs) (Machine.ordinary (attach s rs).host e)) =
    strip (HostBox.ordinary (attach s ts) (Machine.ordinary (attach s ts).host e)) := by
  cases e <;> rfl

private theorem instruction (s : State) (quiet : Machine.marked p k = false)
    (rs ts : Machine.Tape obs) (bit : Bool) :
    strip (HostReserve.perform (fun _ => bit) p (attach s rs) k) =
    strip (HostReserve.perform (fun _ => heap p k && bit) p (attach s ts) k) := by
  cases reserve : HostReserve.marked p k with
  | true =>
    simp only [HostReserve.perform,heap,reserve,ite_true,Bool.true_or,Bool.true_and,attach]
    cases prepare p s.calls k <;> cases s.stock <;> rfl
  | false =>
    simp only [HostReserve.perform,heap,reserve,Bool.false_eq_true,ite_false,Bool.false_or]
    cases tag : HostBox.marked p k with
    | true =>
      simp only [HostBox.perform,tag,ite_true,Bool.true_and]
      have eq : allocate (fun _ => bit) p (attach s rs) k =
          allocate (fun _ => bit) p (attach s ts) k := rfl
      rw [eq]
      cases allocate (fun _ => bit) p (attach s ts) k <;> rfl
    | false =>
      simp only [HostBox.perform,tag,Bool.false_eq_true,ite_false,Machine.perform,quiet]
      exact plain s (Calls.perform p s.calls k) rs ts

theorem quietStep {stack : Raw.Spine C} (quiet : atTop cur (Machine.marked p) stack = false) :
    select (operation cur p f s stack) bit x =
    select (operation cur p f s stack) (atTop cur (heap p) stack && bit) y := by
  cases stack with
  | nil => rfl
  | cons top rest =>
    cases top with
    | loop l phase =>
      cases phase
      · rfl
      · exact plain s (Calls.branch s.calls l.cond) (fun _ => x) (fun _ => y)
      · rfl
    | block pos =>
      simp only [select,operation,effectAt,atTop] at *
      cases eq : cur.fetch pos with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [eq] at quiet
        exact instruction s (p := p) (k := stmt.kind) quiet (fun _ => x) (fun _ => y) bit

#print axioms quietStep
end Makoto.S1.HostReserve.VC
