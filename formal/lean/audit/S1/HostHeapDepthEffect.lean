import HostHeapDepthCall
import HostHeapContracts

/-! Room is invisible to the host, box and vector site checks.
    The same allocation bit and host reply work at both depths. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def expand (k : Nat) (s : State) : State := {s with calls := boost k s.calls}
def expanded (k : Nat) (d : Change) : Change := {d with data := expand k d.data}

variable {obs : Obs} {p : Schema.Program} {f : Func} {op : StmtKind} {k : Nat}
  {s : State} {o : Oracle} {rs : Machine.Tape obs}

def plain (s : State) (rs : Machine.Tape obs) (e : X Calls.Change) :=
  strip (HostBox.ordinary (attach s rs) (Machine.ordinary (attach s rs).host e))

theorem mapped {a b : X Calls.Change} (ok : Tracks (lifted k) a b) :
    Tracks (expanded k) (plain s rs a) (plain (expand k s) rs b) := by
  rcases ok with rfl | rfl
  · exact .inl rfl
  cases a <;> exact .inr rfl

theorem site :
    Tracks (expanded k) (strip (HostReserve.perform o p (attach s rs) op))
      (strip (HostReserve.perform o p (attach (expand k s) rs) op)) := by
  have same : HostReserve.prepare p (boost k s.calls) op = HostReserve.prepare p s.calls op := by
    unfold HostReserve.prepare
    split <;> rfl
  by_cases res : HostReserve.marked p op = true
  · simp only [HostReserve.perform,res,ite_true,attach,same,expand]
    cases ready : HostReserve.prepare p s.calls op with
    | none => exact .inr rfl
    | some a => cases s.stock <;> exact .inr rfl
  simp only [HostReserve.perform,if_neg res]
  by_cases box : HostBox.marked p op = true
  · have eq : allocate o p (attach (expand k s) rs) op = allocate o p (attach s rs) op := rfl
    simp only [HostBox.perform,box,ite_true,eq]
    cases allocate o p (attach s rs) op <;> exact .inr rfl
  simp only [HostBox.perform,if_neg box]
  by_cases host : Machine.marked p op = true
  · have eq : Machine.check p (expand k s).calls op = Machine.check p s.calls op := rfl
    simp only [Machine.perform,host,ite_true,attach,eq]
    cases Machine.check p s.calls op with
    | none => exact .inr rfl
    | some pair =>
      obtain ⟨g,a⟩ := pair
      simp only [expand,boost]
      cases HostLive.step p g op obs s.calls.live.store s.world (rs 0 a).val <;> exact .inr rfl
  simp only [Machine.perform,if_neg host]
  exact mapped perform

theorem effect {stack : Spine Window} :
    Tracks (expanded k) (strip (operation machine p f s stack o rs))
      (strip (operation machine p f (expand k s) stack o rs)) := by
  match stack with
  | [] => exact .inr rfl
  | .block x :: _ =>
    simp only [operation,effectAt]
    cases machine.fetch x with
    | none => exact .inr rfl
    | some pair => exact site
  | .loop l .head _ :: _ => exact mapped branch
  | .loop _ .top _ :: _ => exact .inr rfl
  | .loop _ .body _ :: _ => exact .inr rfl

theorem selectAt {stack : Spine Window} {bit : Bool} {x : Machine.Choice obs} :
    Tracks (expanded k) (select (operation machine p f s stack) bit x)
      (select (operation machine p f (expand k s) stack) bit x) := effect

end Makoto.S1.HostReserve.VC.Depth
