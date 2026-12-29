import HostSubsetReserve

/-! An inhabited entry of the released parent reaches a synchronization
    primitive that the ordinary allocation machine cannot execute.
    Use only admitted host replies, and preserve the actual rejection. -/

namespace Makoto.S1.HostReserve.VC.Package.Echo.Parent
open Schema Raw.Full Raw.Full.Goal HostLive HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def emptyObs : Machine.Obs := fun _ _ => []

def inputsAt (fd : Int) : Machine.Tape emptyObs := fun n site =>
  let r : Host.Reply := if n < 2 then ⟨-2,List.replicate 8 0⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def root : Input :=
  ⟨10,[],⟨64,3⟩,64,0,Effects.World.finite [],Calls.noInput⟩

abbrev Memory := HostBox.Memory emptyObs
def grant : HostBox.Oracle := fun _ => true
abbrev driver := HostReserve.engine emptyObs grant

def atMutex (c : Raw.Config Raw.Window) (s : Memory) : Bool :=
  c.live.fid == 10 && s.host.calls.live.fid == 10 && c.ticks == 28 &&
  s.host.world.history.length == 3 &&
  match c.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 8) (.Fn 24) [.Value (.Move 7)] [],12,_⟩,_) => true
    | _ => false
  | _ => false

def walk (p : Schema.Program) (f : Func) : Nat → Raw.Config Raw.Window → Memory → Bool
  | 0,_,_ => false
  | n+1,c,s =>
    if spent Raw.machine root.budget c then false else
    match effectAt Raw.machine driver p f s c.live.stack with
    | .error .invalid => atMutex c s
    | .error _ => false
    | .ok d =>
      let e := Raw.step Raw.machine p root.budget d.advice c
      driver.shape p f d.data && decide (e.status = .running) && d.result.isNone &&
        walk p f n e.state d.data

def request := actual root grant (inputsAt 1)

def check (p : Schema.Program) : Bool :=
  match p.fns[10]?, Raw.beginAt Raw.machine p 10, p.fns[24]? with
  | some f,some c,some g =>
    f.params.isEmpty && f.requires.isEmpty && g.body.isNone &&
      (match g.intrinsic with | some (.Sync .MutexNew) => true | _ => false) &&
      (Calls.prepare p f []).any fun s => walk p f 64 c (HostBox.start request f s)
  | _,_,_ => false

variable {p : Schema.Program} {f : Func} {n : Nat} {c : Raw.Config Raw.Window} {s : Memory}

theorem witnessed (ok : walk p f n c s = true) :
    drive Raw.machine driver p f root.budget n c s = .rejected .invalid 12 29 ∧
    ∃ k z t, k < n ∧ Live Raw.machine driver p f root.budget k c s z t ∧
      atMutex z t = true ∧ spent Raw.machine root.budget z = false ∧
      effectAt Raw.machine driver p f t z.live.stack = .error .invalid := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i room
    rw [drive,if_neg room]
    split at ok <;> try contradiction
    · rename_i bad
      refine ⟨?_,0,c,s,Nat.zero_lt_succ _,.here _ _,ok,Bool.eq_false_iff.mpr room,bad⟩
      rw [bad]
      simp only [atMutex,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨_,_⟩,ticks⟩,_⟩,kind⟩ := ok
      split at kind <;> try contradiction
      rename_i w rest stack
      split at kind <;> try contradiction
      rename_i span tail got
      rw [ticks]
      simp [Raw.Full.place,stack,got]
    · rename_i d ran
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
      obtain ⟨⟨⟨shaped,run⟩,value⟩,later⟩ := ok
      obtain ⟨failed,k,z,t,small,path,hit⟩ := ih later
      refine ⟨?_,k+1,z,t,Nat.succ_lt_succ small,.more ⟨ran,shaped,run,value⟩ path,hit⟩
      simp only [ran,shaped,ite_true,run,value,failed]
      rfl

structure Witness (p : Schema.Program) : Prop where
  reached : ∃ f g c t, p.fns[10]? = some f ∧ f.params = [] ∧ f.requires = [] ∧
    Raw.beginAt Raw.machine p 10 = some c ∧ Calls.prepare p f [] = some t ∧
    p.fns[24]? = some g ∧ g.body = none ∧ g.intrinsic = some (.Sync .MutexNew) ∧
    ∃ k z s, k < 64 ∧ Live Raw.machine driver p f root.budget k c (HostBox.start request f t) z s ∧
      atMutex z s = true ∧ spent Raw.machine root.budget z = false ∧
      effectAt Raw.machine driver p f s z.live.stack = .error .invalid
  failed : HostReserve.enter p request = .rejected .invalid 12 29

theorem evidence (ok : check p = true) : Witness p := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i f c g fn start syn
  simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨args,pre⟩,empty⟩,op⟩,t,prepared,ran⟩ := ok
  obtain ⟨failed,path⟩ := witnessed ran
  split at op <;> try contradiction
  refine ⟨⟨f,g,c,t,fn,args,pre,start,prepared,syn,empty,by assumption,path⟩,?_⟩
  simp only [HostReserve.enter,request,actual,root,show ¬ (3:Nat) = 0 by decide,ite_false,
    fn,start,prepared]
  exact failed

theorem impossible [Meaning] (failure : Witness p) : ¬slot Bound.verified p 0 10 := by
  intro safe
  obtain ⟨f,g,c,t,fn,args,pre,start,_⟩ := failure.reached
  have body : ∃ code, f.body = some code := by
    simp only [Raw.beginAt,fn,Option.bind_eq_bind,Option.bind_eq_some_iff] at start
    obtain ⟨a,found,code,body,_⟩ := start
    cases found
    exact ⟨code,body⟩
  obtain ⟨code,present⟩ := body
  have good : Static.Admissible p f [] := by
    constructor <;> simp [args]
  have legal : Requires p f [] := by simp [Requires,Within,pre]
  have run := (safe f code fn present [] good legal Calls.noInput).1
    root.budget (by decide) emptyObs root.world
  have accepted : satisfies p root emptyObs true (Bound.visiblePost (promises [])) := run.1 64
  obtain ⟨_,_,_,_,_,_,_,all⟩ := accepted
  specialize all grant (inputsAt 1)
  dsimp only at all
  have bad := failure.failed
  unfold request at bad
  rw [bad] at all
  exact absurd all.1 (by decide)

end Makoto.S1.HostReserve.VC.Package.Echo.Parent
