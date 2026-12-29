import EchoTerminalSeed

/-! One Core byte stream determines the question proofs, the parent and
    the worker. From a concrete accepted socket the count update creates
    the fork state. The worker's actual tape supplies the closing replies
    used by the finite projected service schedule. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
open Schema Raw Full Goal Capture Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def verify (bs : List UInt8) :=
  EchoParent.combined bs && Turn.verify bs &&
    (EchoReceive.decode bs).any fun p => p.fns[10]?.any fun f =>
      decide (f.locals.length = 50) && Listener.accepts p f

def worker (fd : Int) (input : Calls.Oracle) : Calls.State :=
  ⟨⟨7,EchoStart.entry fd 1,[],[],none⟩,input,[],1⟩

def parent (up : Store) (input : Calls.Oracle) : Calls.State :=
  ⟨⟨10,up,[],[],none⟩,input,[],1⟩

def sender (d : Turn.Code) : Budget := ⟨d.bound,1⟩
def fuel (d : Turn.Code) := 10*d.bound+4

/-- This is reachability for one granted spawn and a finite closing schedule.
    Task identifiers and cells come from the same initial pool throughout. -/
def Completes (p : Schema.Program) (f : Func) (sp : EchoParent.Spans) (d : Turn.Code)
    (listener fd : Int) (base : Meaning) (input : Calls.Oracle)
    {obs : Machine.Obs} (w : IOState obs) : Prop :=
  let r := pool fd
  let m := worker fd input
  Good owns r ∧ r.Valid (seedSpec fd) 10 ∧
  ∃ up, EchoParent.Poll (accepted listener fd) listener 1 1 0 ∧
    EchoCounter.Accepted.tick f (accepted listener fd) = .ok up ∧
    EchoParent.Fork p cells fd 1 up ∧
    EchoParent.FirstRead p d.fn d.body d.span cells fd 1 (cells.worker fd 1) m
      w.world w.tape ⟨11,2⟩ ∧
    ∃ es last z,
      Stream p d m fd 1 base (sender d) (fuel d) r.tasks.next 0
        (EchoStart.initialized fd 1) w initial 0 es last z ∧
      Ordered p es ∧
      es.all (agrees p d.stmt cells.mutexId cells.counterId cells.counterTag r.tasks.next) = true ∧
      Turn.Finish p d m fd 1 last z ∧ Returns p d cells last fd 0 z ∧
      let workerReply := (z.tape 0 (EchoClose.net fd)).val
      let listenerStatus := EchoParent.status (Machine.tail z.tape) (Listener.net listener)
      let checkStore := Listener.saved up listenerStatus
      let a : Tail := ⟨f,checkStore,d.atomic,workerReply.status,listenerStatus⟩
      Listener.Checked p f (parent up input) up listener (plus 0) sp
        (EchoClose.charged z.world) (Machine.tail z.tape) checkStore ∧
      Terminal ⟨p,d.stmt,cells,es,⟨26,2⟩,26,blocked⟩ a r fd 1 0 0 0

variable {p : Schema.Program} {d : Turn.Code} {f : Func}
  {fa : EchoParent.FailureSpans} {setup : EchoParent.SetupSpans} {sp : EchoParent.Spans}

theorem completes (release : EchoProgram.Release p) (entry : EchoParent.Site p f fa setup sp)
    (site : Turn.Site p d) (suffix : Listener.accepts p f = true)
    (listener fd : Int) (pos : 0 ≤ listener) (signed : Data.inRange .I64 listener = true)
    (opened : 0 ≤ fd) (bound : Data.inRange .I64 fd = true)
    (base : Meaning) (input : Calls.Oracle) {obs : Machine.Obs} (w : IOState obs) :
    Completes p f sp d listener fd base input w := by
  obtain ⟨up,before,tick,fork,poll,late⟩ := counted entry listener fd pos signed opened bound
  have transfer : EchoTransfer.check p = true :=
    (Bool.and_eq_true_iff.mp release.program.parent).2
  have detach : EchoDetach.check p = true := (Bool.and_eq_true_iff.mp transfer).2
  have run := lastWorker (old := 0) (x := 0) (y := 0) (r := pool fd)
    (m := worker fd input) (b := sender d) (fuel := fuel d)
    fork entry site detach suffix poll late (by decide) (by decide)
    (good fd) (valid fd) rfl rfl (Nat.le_refl _) rfl rfl rfl (Nat.zero_lt_succ 0)
    ⟨11,2⟩ (by decide) (by decide) (Nat.zero_lt_succ 0) (Nat.le_refl _) (Nat.le_refl _)
    base w (parent up input) rfl rfl
  exact ⟨good fd,valid fd,up,before,tick,fork,run⟩

theorem certified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f fa setup sp d, (∀ q, Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
      EchoParent.Site p f fa setup sp ∧ f.locals.length = 50 ∧ Turn.Site p d ∧
      (∃ m, Follows p m) ∧
      ∀ m, Follows p m → @EchoProgram.AllQuestions p m ∧
        ∀ listener fd : Int, 0 ≤ listener → Data.inRange .I64 listener = true →
          0 ≤ fd → Data.inRange .I64 fd = true →
          ∀ input obs (w : IOState obs), Completes p f sp d listener fd m input w := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨left,right⟩,r,read,g,index,width,suffix⟩ := ok
  obtain ⟨p,f,fa,setup,sp,unique,svc,entry,model,_⟩ := EchoParent.certified left
  obtain ⟨q,same,d,site⟩ := Turn.certified (Bool.and_eq_true_iff.mp left).2 right
  have qeq := (unique q).mp ((same q).mpr rfl)
  subst q
  have dec : decodeAll bs = some r := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  have req := (unique r).mp (represents dec)
  subst r
  have geq := Option.some.inj (index.symm.trans entry.fn)
  subst g
  have release := svc.boundaries.questions
  refine ⟨p,f,fa,setup,sp,d,unique,release,entry,width,site,model,?_⟩
  intro m follows
  refine ⟨@EchoProgram.Release.all p release m follows,?_⟩
  intro listener fd lo fits pos signed input obs w
  exact completes release entry site suffix listener fd lo fits pos signed m input w

/-- A particular instance needs only the successful byte check. A legal
    choice exists for every host request, including unobserved requests.
    The explicit reachable exit is in the scheduler projection. -/
theorem witness {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f sp d m, ∃ w : IOState (fun _ _ => []), ∃ es last z,
      (∀ q, Represents bs q ↔ q = p) ∧ @EchoProgram.AllQuestions p m ∧
      Completes p f sp d 11 17 m Calls.noInput w ∧
      Stream p d (worker 17 Calls.noInput) 17 1 m (sender d) (fuel d)
        (pool 17).tasks.next 0 (EchoStart.initialized 17 1) w initial 0 es last z ∧
      ∃ tail : Tail, Terminal ⟨p,d.stmt,cells,es,⟨26,2⟩,26,blocked⟩ tail (pool 17) 17 1 0 0 0 ∧
        Reachable (Joint.service ⟨p,d.stmt,cells,es,⟨26,2⟩,26,blocked⟩ tail)
          (.running (pool 17)) (.exit (number 0 .U8)) := by
  obtain ⟨p,f,_,_,sp,d,unique,_,_,_,_,⟨m,follows⟩,run⟩ := certified ok
  obtain ⟨all,one⟩ := run m follows
  obtain ⟨rs⟩ := Machine.possible (fun _ _ => [])
  let w : IOState (fun _ _ => []) := ⟨Effects.World.finite [],rs⟩
  have result := one 11 17 (by decide) (by decide) (by decide) (by decide) Calls.noInput _ w
  have copy := result
  obtain ⟨_,_,_,_,_,_,_,es,last,z,stream,_,_,_,_,_,term⟩ := copy
  exact ⟨p,f,sp,d,m,w,es,last,z,unique,all,result,stream,_,term,term.exits⟩

#print axioms witness
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
