import HostHeapStaticCheck
import HostReserveRun

/-! Compose checked data effects with control in the mixed engine. The
    continuation is arbitrary and can include further allocations, host
    steps, failures or a return through additional suspended frames. -/
namespace Makoto.S1.HostReserve.Stack
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f g : Func} {s t : Memory obs}
  {b : Raw.Budget} {c e : Config Window} {x next : Window} {k : Spine Window}
  {stmt : Stmt} {oracle : Oracle} {mark : Mark}

def resume (c : Config Window) (next : Window) (k : Spine Window) (cost : Nat) : Config Window :=
  ⟨{c.live with stack := .block next :: k, waited := false},c.saved,c.ticks+cost⟩

theorem proceed (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (stmt,next)) (time : c.ticks < b.steps)
    (run : HostReserve.perform oracle p s stmt.kind = .ok {data := t})
    (shape : Calls.shape p t.host.calls = true)
    (event : Raw.step machine p b {} c = ⟨mark,.running,e⟩) (root : Func) (n : Nat) :
    drive machine (HostReserve.engine obs oracle) p root b (n+1) c s =
      (drive machine (HostReserve.engine obs oracle) p root b n e t).before {data := t} := by
  have unpaid : spent machine b c = false := by
    simp [spent,top,found,Nat.not_le.mpr time]
  have action : effectAt machine (HostReserve.engine obs oracle) p root s c.live.stack =
      .ok {data := t} := by
    rw [top,effectAt,found]
    exact run
  have well : (HostReserve.engine obs oracle).shape p root t = true := shape
  rw [drive]
  simp only [unpaid,Bool.false_eq_true,if_false,action,well,if_true,event]

/-- The child is a two-statement body. The first site must dispatch as
    an ordinary intrinsic. Both saved stacks resume at the next site. -/
theorem nested {dst : Option Nat} {j : Nat} {args : List Arg} {ghosts : List Spec}
    {op : StmtKind} {arg : Option Schema.Operand} {site first last : Nat}
    {loc sp ep : Span} {v w : Memory obs}
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨.Call dst (.Fn j) args ghosts,site,loc⟩,next))
    (fn : p.fns[j]? = some g)
    (body : g.body = some [⟨op,first,sp⟩,⟨.Return arg,last,ep⟩])
    (plain : Raw.plan p {} ⟨op,first,sp⟩ = .next)
    (time : c.ticks+3 ≤ b.steps) (depth : c.saved.length+1 < b.depth)
    (enter : HostReserve.perform oracle p s (.Call dst (.Fn j) args ghosts) = .ok {data := v})
    (perform : HostReserve.perform oracle p v op = .ok {data := w})
    (leave : HostReserve.perform oracle p w (.Return arg) = .ok {data := t})
    (one : Calls.shape p v.host.calls = true) (two : Calls.shape p w.host.calls = true)
    (three : Calls.shape p t.host.calls = true) (root : Func) (n : Nat) :
    drive machine (HostReserve.engine obs oracle) p root b (n+3) c s =
      (((drive machine (HostReserve.engine obs oracle) p root b n
        (resume c next k 3) t).before {data := t}).before {data := w}).before {data := v} := by
  let code : Block := [⟨op,first,sp⟩,⟨.Return arg,last,ep⟩]
  let child (pc : Nat) : Config Window :=
    ⟨⟨j,[.block ⟨code,pc⟩],false,false⟩,(resume c next k 1).live::c.saved,c.ticks+1+pc⟩
  have start : Raw.step machine p b {} c = ⟨.call,.running,child 0⟩ := by
    have low : ¬ c.saved.length + 1 ≥ b.depth := by omega
    rw [Static.fetched' top found (by omega) rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,low,if_false]
    rfl
  have atFirst : machine.fetch ⟨code,0⟩ = some (⟨op,first,sp⟩,⟨code,1⟩) := rfl
  have atLast : machine.fetch ⟨code,1⟩ = some (⟨.Return arg,last,ep⟩,⟨code,2⟩) := rfl
  have t₁ : (child 0).ticks < b.steps := by dsimp [child]; omega
  have t₂ : (child 1).ticks < b.steps := by dsimp [child]; omega
  have middle : Raw.step machine p b {} (child 0) = ⟨.next,.running,child 1⟩ := by
    rw [Static.fetched' (k := []) rfl atFirst t₁ rfl,plain]
    rfl
  have endStep : Raw.step machine p b {} (child 1) = ⟨.ret,.running,resume c next k 3⟩ := by
    rw [Static.fetched' (k := []) rfl atLast t₂ rfl]
    rfl
  rw [proceed top found (by omega) enter one start,
      proceed (k := []) rfl atFirst t₁ perform two middle,
      proceed (k := []) rfl atLast t₂ leave three endStep]

end Makoto.S1.HostReserve.Stack
