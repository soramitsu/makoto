import HostHeapCountEffect

/-! One generation step follows exactly one event of the mixed
    interpreter. The proof keeps the charged ticks separate from
    transitions such as a pop or a loop guard decision. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Job where
  p : Schema.Program
  f : Func
  obs : Obs
  b : Budget
  e : Context
  last : Nat

def Job.cfg (j : Job) (tick : Nat) (k : Spine Window) : Config Window :=
  ⟨⟨j.e.fid,k,false,false⟩,[],tick⟩

def Job.post (j : Job) : VC.Goal Window :=
  fun c s v => v = num 0 ∧ c.ticks = j.b.steps ∧ s.next = j.last

def Job.runs (j : Job) (fuel tick : Nat) (k : Spine Window) (s : State) :=
  VC.generate machine j.p j.f j.obs j.b false j.post fuel (j.cfg tick k) s

variable {j : Job} {h : Header} {fuel tick tick' : Nat} {s t : State} {out : Bool → State}
  {k k' : Spine Window} {a : Advice} {m : Raw.Mark} {w y : Window} {op : StmtKind}
  {siteId : Nat} {span : Span}

theorem advance
    (room : spent machine j.b (j.cfg tick k) = false)
    (effect : ∀ grant, ∀ x : Machine.Choice j.obs,
      select (operation machine j.p j.f s k) grant x = .ok {data := out grant,advice := a})
    (control : Raw.step machine j.p j.b a (j.cfg tick k) = ⟨m,.running,j.cfg tick' k'⟩)
    (shaped : ∀ grant, Calls.shape j.p (out grant).calls = true)
    (later : ∀ grant, j.runs fuel tick' k' (out grant)) :
    j.runs (fuel+1) tick k s := by
  unfold Job.runs
  rw [VC.generate,VC.step,if_neg (by rw [room];decide)]
  intro grant x
  change VC.follow machine j.p j.b false j.post _ (j.cfg tick k)
    (select (operation machine j.p j.f s k) grant x)
  rw [effect]
  simp only [VC.follow,control]
  exact ⟨shaped grant,later grant⟩

theorem instruction
    (pos : machine.fetch w = some (⟨op,siteId,span⟩,y))
    (room : tick < j.b.steps)
    (effect : ∀ grant, ∀ x : Machine.Choice j.obs,
      site j.p s op grant x = .ok {data := out grant})
    (control : Raw.act machine j.b (j.cfg (tick+1) (.block y::k))
      (Raw.plan j.p {} ⟨op,siteId,span⟩) = ⟨m,.running,j.cfg (tick+1) k'⟩)
    (shaped : ∀ grant, Calls.shape j.p (out grant).calls = true)
    (later : ∀ grant, j.runs fuel (tick+1) k' (out grant)) :
    j.runs (fuel+1) tick (.block w::k) s := by
  apply advance (m := m) (a := {}) _ _ _ shaped later
  · simp [spent,Job.cfg,pos,room]
  · intro grant x
    simp only [select,operation,effectAt,pos]
    exact effect grant x
  · have enough : ¬tick+1 > j.b.steps := Nat.not_lt.mpr room
    simp only [Raw.step,Raw.dispatch,Job.cfg,pos,Raw.fetch,Bool.and_false,Bool.false_eq_true,
      ite_false,enough]
    exact control

theorem linear
    (pos : machine.fetch w = some (⟨op,siteId,span⟩,y)) (room : tick < j.b.steps)
    (plan : Raw.plan j.p {} ⟨op,siteId,span⟩ = .next)
    (effect : ∀ grant, ∀ x : Machine.Choice j.obs, site j.p s op grant x = .ok {data := t})
    (shaped : Calls.shape j.p t.calls = true)
    (later : j.runs fuel (tick+1) (.block y::k) t) :
    j.runs (fuel+1) tick (.block w::k) s :=
  instruction (m := .next) (out := fun _ => t) pos room effect
    (by rw [plan]; rfl) (fun _ => shaped) (fun _ => later)

theorem pop (done : machine.fetch w = none)
    (shaped : Calls.shape j.p s.calls = true)
    (later : j.runs fuel tick k s) :
    j.runs (fuel+1) tick (.block w::k) s := by
  apply advance (m := .pop) (a := {}) (out := fun _ => s) _ _ _
    (fun _ => shaped) (fun _ => later)
  · simp [spent,Job.cfg,done]
  · intro grant x
    simp only [select,operation,effectAt,done]
    rfl
  · simp only [Raw.step,Raw.dispatch,Job.cfg,done,Raw.fetch]
    rfl

theorem top {l : Raw.Loop} {fresh : Bool} (room : tick < j.b.steps)
    (shaped : Calls.shape j.p s.calls = true)
    (later : j.runs fuel (tick+1) (.block (machine.start l.head)::.loop l .head false::k) s) :
    j.runs (fuel+1) tick (.loop l .top fresh::k) s := by
  apply advance (m := .enter) (a := {}) (out := fun _ => s) _ _ _
    (fun _ => shaped) (fun _ => later)
  · simp [spent,Job.cfg,room]
  · intro grant x; rfl
  · have enough : ¬tick+1 > j.b.steps := Nat.not_lt.mpr room
    simp only [Raw.step,Raw.dispatch,Job.cfg,Raw.phaseStep,enough,ite_false]
    rfl

theorem again {l : Raw.Loop}
    (shaped : Calls.shape j.p s.calls = true)
    (later : j.runs fuel tick (.loop l .top false::k) s) :
    j.runs (fuel+1) tick (.loop l .body false::k) s :=
  advance (m := .next) (a := {}) (out := fun _ => s) rfl (fun _ _ => rfl) rfl
    (fun _ => shaped) (fun _ => later)

#print axioms advance
#print axioms instruction
#print axioms linear
#print axioms pop
#print axioms top
#print axioms again

end Makoto.S1.HostReserve.VC.Count
