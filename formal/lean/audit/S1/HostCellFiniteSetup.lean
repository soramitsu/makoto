import HostCellFiniteEntry
import HostMutexSequence

/-! Recover both constructors and option arms using the same larger
    worker-independent budget. Carry the suspended parent, allocation
    cursor and handle frame through the two real granted wrappers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def setup (p : Schema.Program) (q : Start) : Option Chain := do
  let d ← make p budget q
  let a := created d 1
  guard (hole a 9)
  let c ← advance p budget a (.take 13 9 34 8)
  let u := output (initial q) d grant c
  guard (hole u 10 && hole u 11 && hole u 12)
  let yes ← unwrapPath p budget u .mutex true
  let no ← unwrapPath p budget u .mutex false
  let t : Ticket := ⟨q,d,c,yes,no⟩
  let mid := t.accepted grant
  let (ctrl,next) ← counterPath p budget mid
  let v := counterResult grant mid ctrl next 2 3
  guard (hole v 15 && hole v 16 && hole v 17)
  let good ← unwrapPath p budget v .atomic true
  let bad ← unwrapPath p budget v .atomic false
  return ⟨t,ctrl,next,good,bad⟩

structure Setup (p : Schema.Program) (s : Chain) : Prop where
  make : Mutex.make p budget s.first.before = some s.first.change
  vacant : hole (created s.first.change 1) 9 = true
  wrap : advance p budget (created s.first.change 1) (.take 13 9 34 8) = some s.first.cursor
  pair : Mutex.Pair p budget grant (Mutex.driver p budget grant (fun _ => .fault .invalid))
    s.firstPool s.first.before s.first.change s.first.cursor
  value : s.first.change.value = EchoLock.stats 0 0
  blank : s.first.before.aux = prior
  moved : s.first.change.after.aux = prior
  first : unwrap p budget (s.first.sent grant) .mutex = some (s.mid grant,none)
  middle : (s.mid grant).aux = setSlot prior 12 (some (wrapped cells.mu))
  path : counterPath p budget (s.mid grant) = some (s.ctrl,s.next)
  second : unwrap p budget (s.sent grant) .atomic = some (s.success grant,none)
  frame : (s.success grant).aux = fixed
  separate : Separate (s.success grant)
  cursor : (s.success grant).data.next = 2

variable {p : Schema.Program} {q : Start} {s : Chain} {f : Func}

private theorem midFrame (t : Ticket) (blank : t.change.after.aux = prior) :
    (t.accepted grant).aux = setSlot prior 12 (some (wrapped cells.mu)) := by
  funext i
  by_cases z : i = 12
  · subst i; rfl
  by_cases x : i = 9 <;> by_cases y : i = 8 <;>
    simp [Ticket.accepted,Ticket.sent,output,initial,created,published,installed,optionSlot,
      setSlot,blank,z,x,y,prior]

private theorem finalFrame (s : Chain) (middle : (s.mid grant).aux =
    setSlot prior 12 (some (wrapped cells.mu))) : (s.success grant).aux = fixed := by
  funext i
  by_cases z : i = 17
  · subst i; rfl
  by_cases x : i = 14 <;> by_cases y : i = 13 <;>
    simp [fixed,EchoShared.install,installed,Chain.success,Chain.sent,counterResult,published,
      register,optionSlot,middle,setSlot,z,x,y,prior]

theorem prepared (first : First p f q) (ok : setup p q = some s) :
    First p f s.first.before ∧ Setup p s := by
  simp only [setup,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,make,_,vacant,c,wrap,_,⟨⟨ten,eleven⟩,twelve⟩,yes,accepted,no,_,x,y,path,
    _,⟨⟨tmp,bind⟩,dst⟩,good,active,bad,_,rfl⟩ := ok
  let t : Ticket := ⟨q,d,c,yes,no⟩
  let s : Chain := ⟨t,x,y,good,bad⟩
  have pair := schedule (r := initial q) (p := p) (q := q) (d := d) rfl
    (Tasks.Table.valid_empty (fun _ v => cell p v)) first.separate make wrap vacant
    grant (fun _ => .fault .invalid)
  have val := Option.some.inj (pair.createdOk.before.symm.trans first.initialized)
  have blank : t.change.after.aux = prior :=
    (congrArg (fun a => a.aux) pair.createdOk.frame).trans first.frame
  have held : (t.sent grant).aux 9 = some (.optional (some (wrapped cells.mu))) := pair.allocated
  obtain ⟨read,sep⟩ := unwrapOk (k := .mutex) (h := cells.mu) accepted pair.distinct held
    rfl (by decide) eleven ten twelve
  have second := counterSlots path sep grant 2 3
  have atom : (s.sent grant).aux 14 = some (.optional (some (wrapped cells.atom))) :=
    second.2.2.2.2.2.2.2.1
  obtain ⟨finish,safe⟩ := unwrapOk (k := .atomic) (h := cells.atom) active second.2.1 atom
    rfl (by decide) bind tmp dst
  have middle := midFrame t blank
  have step : (s.mid grant).data.next = 1 := pair.cursor.trans (by rw [first.cursor])
  exact ⟨first,make,vacant,wrap,pair,val,first.frame,blank,read,middle,path,finish,
    finalFrame s middle,safe,congrArg Nat.succ step⟩

#print axioms prepared
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
