import HostHeapBoundedCalls
import HostHeapDepthEffect
import HostHeapCheck

/-! A check of a quiet instruction may start with any host world, byte
    stream and allocation cursor. The draw bit is fixed only for the
    current instruction. Subsequent grants are quantified afresh. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full HostLive HostBox
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Context where
  offset : Nat
  world : Effects.World
  input : Calls.Oracle

def shift (x : Context) (s : State) : State :=
  {s with calls := replace x.input s.calls,world := x.world,next := x.offset+s.next}

def shifted (x : Context) (d : Change) : Change := {d with data := shift x d.data}

def bump (k : Nat) (t : BoxOracle.State) : BoxOracle.State := {t with next := k+t.next}

variable {obs other : Obs} {p : Schema.Program} {f : Func} {op : StmtKind}
  {s : State} {x : Context} {rs : Machine.Tape obs} {ts : Machine.Tape other} {grant : Bool}

theorem mapped {a b : X Calls.Change} (ok : Tracks (changed x.input) a b) :
    Tracks (shifted x) (Depth.plain s rs a) (Depth.plain (shift x s) ts b) := by
  rcases ok with rfl | rfl
  · exact .inl rfl
  cases a <;> exact .inr rfl

theorem install (k : Nat) (t : BoxOracle.State) (l : Nat) (o : Schema.Operand) :
    BoxOracle.install (fun _ => grant) (bump k t) l o =
    (BoxOracle.install (fun _ => grant) t l o).map (bump k) := by
  simp only [BoxOracle.install,bump,Option.bind_eq_bind,Option.pure_def]
  cases readOperand t.store o with
  | none => rfl
  | some pair =>
    obtain ⟨v,u⟩ := pair
    cases grant <;> cases t.stock <;>
      simp [BoxOracle.draw,Heap.run,Nat.add_assoc] <;> rfl

theorem alloc :
    allocate (fun _ => grant) p (attach (shift x s) ts) op =
    (allocate (fun _ => grant) p (attach s rs) op).map (bump x.offset) := by
  simp only [allocate,attach,shift,replace,HostBox.clear,Option.bind_eq_bind]
  cases p.fns[s.calls.live.fid]? <;> try rfl
  rename_i g
  cases BoxOracle.select op with
  | none => rfl
  | some sel =>
    obtain ⟨l,i,o⟩ := sel
    simp only [Option.bind_some,guard]
    split <;> try rfl
    cases BoxOracle.inputType p g i <;> try rfl
    exact install x.offset (box (attach s rs)) l o

theorem site (ok : closed p = true) (quiet : Machine.marked p op = false) :
    Tracks (shifted x) (strip (HostReserve.perform (fun _ => grant) p (attach s rs) op))
      (strip (HostReserve.perform (fun _ => grant) p (attach (shift x s) ts) op)) := by
  have same : HostReserve.prepare p (replace x.input s.calls) op = HostReserve.prepare p s.calls op := by
    unfold HostReserve.prepare
    split <;> rfl
  by_cases res : HostReserve.marked p op = true
  · simp only [HostReserve.perform,res,ite_true,attach,same,shift]
    cases ready : HostReserve.prepare p s.calls op with
    | none => exact .inr rfl
    | some a =>
      cases s.stock with
      | nil => exact .inr rfl
      | cons =>
        right
        simp only [HostReserve.apply,strip,commit,snapshot,shifted,shift,replace,
          Machine.put,Nat.add_assoc]
  simp only [HostReserve.perform,if_neg res]
  by_cases box : HostBox.marked p op = true
  · simp only [HostBox.perform,box,ite_true,alloc (rs := rs)]
    cases allocate (fun _ => grant) p (attach s rs) op <;> exact .inr rfl
  simp only [HostBox.perform,if_neg box,Machine.perform,quiet,Bool.false_eq_true,ite_false]
  exact mapped (perform ok)

theorem effect {stack : Spine Window} {a : Machine.Choice obs} {b : Machine.Choice other}
    (ok : closed p = true) (quiet : atTop machine (Machine.marked p) stack = false) :
    Tracks (shifted x) (select (operation machine p f s stack) grant a)
      (select (operation machine p f (shift x s) stack) grant b) := by
  match stack with
  | [] => exact .inr rfl
  | .block pos :: _ =>
    simp only [select,operation,effectAt,atTop] at *
    cases eq : machine.fetch pos with
    | none => exact .inr rfl
    | some pair =>
      obtain ⟨stmt,_⟩ := pair
      rw [eq] at quiet
      exact site ok quiet
  | .loop _ .head _ :: _ => exact mapped branch
  | .loop _ .top _ :: _ => exact .inr rfl
  | .loop _ .body _ :: _ => exact .inr rfl

#print axioms mapped
#print axioms install
#print axioms alloc
#print axioms site
#print axioms effect

end Makoto.S1.HostReserve.VC.Bounded
