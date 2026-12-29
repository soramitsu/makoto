import HostCellFiniteInput

/-! The ordinary parent runs every operation through the parser, bind
    and statistics initializer. Site 12 is where its synchronization
    instruction must transfer to the shared-cell dispatcher. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def atFirst (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 8) (.Fn 24) [.Value (.Move 7)] [],12,_⟩,_) => true
    | _ => false
  | _ => false

def ready (p : Schema.Program) (f : Func) (q : Start) : Bool :=
  q.ctrl.live.fid == 10 && q.data.host.calls.live.fid == 10 && q.ctrl.ticks == 74 &&
    q.data.next == 0 && q.data.host.world.history == [.env,.env,.net] &&
    (store q).locals[3]? == some (number 1 .U64) &&
    (store q).locals[5]? == some (number 1 .I64) &&
    (store q).locals[7]? == some (EchoLock.stats 0 0) && atFirst q &&
    independent p q.ctrl.live.stack && !spent Raw.machine budget q.ctrl &&
    match effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack with
    | .error .invalid => true
    | _ => false

def entry (p : Schema.Program) (f : Func) (r := count) : Option Start := do
  let c ← Raw.beginAt Raw.machine p 10
  let t ← Calls.prepare p f []
  guard (small p f c t)
  let q ← walk p f budget 91 c (HostBox.start (input budget 256 grant r) f t)
  guard (ready p f q)
  return q

structure First (p : Schema.Program) (f : Func) (q : Start) : Prop where
  fn : p.fns[10]? = some f
  state : ∃ c t, Raw.beginAt Raw.machine p 10 = some c ∧ Calls.prepare p f [] = some t ∧
    ∀ o, Live Raw.machine (generic o) p f budget 91 c
      (HostBox.start (input budget 256 o) f t) q.ctrl q.data
  original : ∀ o, HostReserve.enter p (input root.budget 64 o) = .rejected .limit 16 53
  failed : ∀ o, HostReserve.enter p (input budget 256 o) = .rejected .invalid 12 75
  place : Raw.Full.place Raw.machine q.ctrl.live.stack = 12
  active : q.ctrl.live.fid = 10
  call : q.data.host.calls.live.fid = 10
  tick : q.ctrl.ticks = 74
  cursor : q.data.next = 0
  history : q.data.host.world.history = [.env,.env,.net]
  cap : (store q).locals[3]? = some (number 1 .U64)
  listener : (store q).locals[5]? = some (number 1 .I64)
  initialized : (store q).locals[7]? = some (EchoLock.stats 0 0)
  frame : q.aux = prior
  separate : Separate q

theorem entered {p : Schema.Program} {f : Func} {q : Start} (fn : p.fns[10]? = some f)
    (ok : entry p f = some q) : First p f q := by
  simp only [entry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨c,init,t,prep,_,short,before,path,_,hit,rfl⟩ := ok
  simp only [ready,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨active,call⟩,tick⟩,cursor⟩,history⟩,cap⟩,listener⟩,stats⟩,
    site⟩,plain⟩,room⟩,fault⟩ := hit
  have outside : Raw.Full.place Raw.machine before.ctrl.live.stack = 12 := by
    unfold atFirst at site
    split at site <;> try contradiction
    rename_i w tail top
    split at site <;> try contradiction
    rename_i loc rest found
    simp [Raw.Full.place,top,found]
  have blank := (walked path grant).1
  refine ⟨fn,⟨c,t,init,prep,fun o => (walked path o).2.1⟩,fun o => (exhausted fn init prep short o).1,
    fun o => ?_,outside,active,call,tick,cursor,history,cap,listener,stats,blank,?_⟩
  · have bad : effectAt Raw.machine (generic o) p f before.data before.ctrl.live.stack = .error .invalid := by
      rw [unchanged plain o]
      split at fault <;> try contradiction
      assumption
    have stopped := (walked path o).2.2 165 .invalid 12 75 (by
      rw [drive,if_neg (by simp [room]),bad,outside,tick])
    simp only [HostReserve.enter,input,HostReserve.VC.actual,root,budget,
      show ¬ (3:Nat) = 0 by decide,ite_false,fn,init,prep]
    exact stopped
  · intro i has
    rw [blank] at has
    contradiction

#print axioms entered
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
