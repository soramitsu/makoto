import HostCellScheduled

/-! Charge one unit for every running Raw.step in the selected Echo
    parent prefix, including empty block pops. This is a separate fuel
    allowance for a control replay, without changing the host request,
    its stock, its ordinary rejection or the 64-tick budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

abbrev Ctrl := Raw.Config Raw.Window
abbrev Tape := List Raw.Advice

/-- A finite successful prefix, even if the next action would be refused. -/
inductive Path (p : Schema.Program) : Ctrl → Tape → Ctrl → Prop where
  | done (c : Ctrl) : Path p c [] c
  | more {c u : Ctrl} {a : Raw.Advice} {xs : Tape}
      (ran : (Raw.step Raw.machine p root.budget a c).status = .running)
      (later : Path p (Raw.step Raw.machine p root.budget a c).state xs u) :
      Path p c (a::xs) u

/-- Decrement the independent allowance before each dispatch. -/
def replay (p : Schema.Program) : Nat → Ctrl → Tape → Option Ctrl
  | _,c,[] => some c
  | 0,_,_::_ => none
  | n+1,c,a::xs => do
    let e := Raw.step Raw.machine p root.budget a c
    guard (e.status == .running)
    replay p n e.state xs

variable {p : Schema.Program} {c t u : Ctrl} {xs ys : Tape} {f : Func}
  {o : Heap.Oracle} {m v : Memory} {n k : Nat} {q z : Start}

theorem Path.append (left : Path p c xs t) (right : Path p t ys u) :
    Path p c (xs ++ ys) u := by
  induction left with
  | done => exact right
  | more step _ ih => exact .more step (ih right)

theorem Path.charged (h : Path p c xs t) (fuel : Nat) :
    replay p fuel c xs = if xs.length ≤ fuel then some t else none := by
  induction h generalizing fuel with
  | done => simp [replay]
  | more step _ ih =>
    cases fuel with
    | zero => simp [replay]
    | succ n => simp [replay,step,ih n,guard]

theorem Path.actual (h : Path p c xs t) :
    Raw.run Raw.machine p root.budget c xs = (.running,t) := by
  induction h with
  | done => rfl
  | more step _ ih => simpa only [Raw.run,step,Raw.continuing,if_true] using ih

/-- Read advice from the actual ordinary machine. Stop before any failed
    effect. Successful running outcomes are proved below from Live. -/
def collect (p : Schema.Program) (o : Heap.Oracle) (f : Func) :
    Nat → Ctrl → Memory → Tape
  | 0,_,_ => []
  | n+1,c,m =>
    match effectAt Raw.machine (generic o) p f m c.live.stack with
    | .error _ => []
    | .ok d => d.advice ::
        collect p o f n (Raw.step Raw.machine p root.budget d.advice c).state d.data

theorem collected (h : Live Raw.machine (generic o) p f root.budget n c m t v)
    (room : n ≤ k)
    (halt : n < k → effectAt Raw.machine (generic o) p f v t.live.stack = .error .invalid) :
    (collect p o f k c m).length = n ∧ Path p c (collect p o f k c m) t := by
  induction h generalizing k with
  | here =>
    cases k with
    | zero => exact ⟨rfl,.done _⟩
    | succ k =>
      rw [collect,halt (by omega)]
      exact ⟨rfl,.done _⟩
  | more go _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨count,run⟩ := ih (k := k) (by omega) (fun lt => halt (by omega))
      rw [collect,go.1]
      exact ⟨congrArg Nat.succ count,.more go.2.2.1 run⟩

private theorem one {a : Raw.Advice} {op : EchoShared.Op}
    (ok : advance p root.budget q op a = some t) : Path p q.ctrl [a] t := by
  obtain ⟨_,_,_,_,ran,rfl⟩ := stepped ok
  exact .more ran (.done _)

def moves : Tape := [pick true,{},{},{}]

theorem grouped {kind : Tasks.Kind}
    (ok : unwrapPath p root.budget q kind true = some t) : Path p q.ctrl moves t := by
  simp only [unwrapPath,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    beq_iff_eq] at ok
  obtain ⟨_,selected,_,running,_,pop,next⟩ := ok
  exact (one selected).append (.more running (.more pop (one next)))

def group : Tape := ([{},{}] : Tape) ++ moves

theorem setup {s : Chain} (h : Ready p s) (o : Heap.Oracle) :
    Path p s.first.before.ctrl (group ++ group) (s.success o).ctrl := by
  have a : Path p s.first.before.ctrl group (s.mid o).ctrl :=
    (one (made h.first.first).step).append <|
      (one h.first.second).append (grouped (h.first.yes o))
  obtain ⟨_,_,first,second⟩ := counterParts (h.counter o)
  exact a.append ((one first).append ((one (second 2)).append (grouped (h.yes o))))

theorem visit {ops : List EchoShared.Op} (h : Visits p root.budget q ops z) :
    Path p q.ctrl (List.replicate ops.length {}) z.ctrl := by
  induction h with
  | nil => exact .done _
  | cons _ _ _ _ ran _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .more ran ih

variable {s : Chain} {header launch child : Start}

/-- The first argument to collect is fixed to grant only while the
    ordinary prefix precedes the very first oracle consultation. -/
def begin (p : Schema.Program) : Option (Ctrl × Tape) := do
  let f ← p.fns[10]?
  let c ← Raw.beginAt Raw.machine p 10
  let t ← Calls.prepare p f []
  return (c,collect p grant f root.fuel c
    (HostBox.start HostReserve.VC.Package.Echo.Parent.request f t))

def counted (p : Schema.Program) : Bool :=
  (begin p).any fun (_,xs) => xs.length == 31

theorem prefixRun (found : locate p = some q) (ok : counted p = true) :
    ∃ c xs, Raw.beginAt Raw.machine p 10 = some c ∧ begin p = some (c,xs) ∧
      xs.length = 31 ∧ Path p c xs q.ctrl := by
  obtain ⟨f,c,t,fn,atRoot,prepared,start⟩ := (actual found).state
  obtain ⟨n,small,live⟩ := (start grant).trace
  obtain ⟨_,run⟩ := collected live (Nat.le_of_lt small) (fun _ => (start grant).fault)
  simp only [counted,begin,fn,atRoot,prepared,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.any_some,beq_iff_eq] at ok
  refine ⟨_,_,atRoot,?_,ok,run⟩
  simp [begin,fn,atRoot,prepared]

def tape (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (header : Start) :
    Option (Ctrl × Tape) := do
  let (c,xs) ← begin p
  let f ← p.fns[10]?
  let v := s.lastNode o
  let a := collect p o f setupSites.length v.ctrl v.data
  let b := collect p o f acceptSites.length header.ctrl header.data
  let endAt := List.replicate EchoShared.launch.length ({} : Raw.Advice)
  return (c,xs ++ (group ++ group) ++ a ++ b ++ endAt)

def run (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (header : Start) (fuel : Nat) :
    Option Ctrl := do
  let (c,xs) ← tape p o s header
  replay p fuel c xs

structure Exact (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (header z : Start) : Prop where
  trace : ∃ c xs, Raw.beginAt Raw.machine p 10 = some c ∧ tape p o s header = some (c,xs) ∧
    xs.length = 74 ∧ Path p c xs z.ctrl ∧ Raw.run Raw.machine p root.budget c xs = (.running,z.ctrl)
  ticks : z.ctrl.ticks = 62
  charged : ∀ fuel, run p o s header fuel = if 74 ≤ fuel then some z.ctrl else none

theorem exactFuel (h : Scheduled p o s header launch z child) (ok : counted p = true) :
    Exact p o s header z := by
  have ready := joined h.approach.joined
  obtain ⟨c,xs,entry,first,count,ordinary⟩ := prefixRun ready.first.read ok
  obtain ⟨f,fn,left,right⟩ := h.approach.traces
  obtain ⟨la,pathA⟩ := collected left.result.1 (Nat.le_refl _) (fun n => absurd n (Nat.lt_irrefl _))
  obtain ⟨lb,pathB⟩ := collected right.result.1 (Nat.le_refl _) (fun n => absurd n (Nat.lt_irrefl _))
  have built : Path p s.first.before.ctrl (group ++ group) (s.lastNode o).ctrl := by
    simp only [Chain.lastNode,h.approach.one,h.approach.two,if_true]
    exact setup ready o
  let v := s.lastNode o
  let a := collect p o f setupSites.length v.ctrl v.data
  let b := collect p o f acceptSites.length header.ctrl header.data
  let all := xs ++ (group ++ group) ++ a ++ b ++ List.replicate EchoShared.launch.length ({} : Raw.Advice)
  have path : Path p c all z.ctrl :=
    (((ordinary.append built).append pathA).append pathB).append (visit h.checked)
  have program : tape p o s header = some (c,all) := by simp [tape,first,fn,all,a,b,v]
  have length : all.length = 74 := by
    simp only [all,List.length_append,List.length_replicate,count,a,b,v,la,lb]
    rfl
  refine ⟨⟨_,_,entry,program,length,path,path.actual⟩,h.control,fun fuel => ?_⟩
  simp [run,program,path.charged fuel,length]

theorem Exact.boundary (h : Exact p o s header z) :
    run p o s header root.fuel = none ∧ run p o s header 73 = none ∧
    run p o s header 74 = some z.ctrl ∧ z.ctrl.ticks = 62 := by
  exact ⟨h.charged _ |>.trans (if_neg (by decide)),h.charged _ |>.trans (if_neg (by decide)),
    h.charged _ |>.trans (if_pos (Nat.le_refl _)),h.ticks⟩

#print axioms Path.charged
#print axioms collected
#print axioms exactFuel
#print axioms Exact.boundary

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
