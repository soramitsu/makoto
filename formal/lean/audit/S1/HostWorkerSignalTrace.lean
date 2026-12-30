import HostWorkerSignalSleep

/-! Interleave the two scheduler projections. Checked selections can
    vary the chosen task, spawn decision, park time and notification
    order. No choice of wake value is supplied by a caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener
variable {base : Mutex.Machine} {i tag minimum slice : Nat} {yes : Bool}
    {a : HostBox.Request emptyObs} {act : Mutex.Act} {budget : Raw.Budget}

variable {s t : Joint} {now : Nat}

inductive Choice where
  | select (slot : Nat) (grant : Bool)
  | signal (worker : Nat)
  | park (now : Nat)
  | wake

def step (p : Schema.Program) (b budget : Raw.Budget)
    (base : Mutex.Machine) (s : Joint) : Choice → Option Joint
  | .select i yes => turn p b base s i yes
  | .signal i => notify p b base s i
  | .park now => sleep p budget s now
  | .wake => resume p budget s

def play (p : Schema.Program) (b budget : Raw.Budget)
    (base : Mutex.Machine) : Joint → List Choice → Option Joint
  | s,[] => some s
  | s,k::ks => do
    let t ← step p b budget base s k
    play p b budget base t ks

inductive Event (p : Schema.Program) (b budget : Raw.Budget)
    (base : Mutex.Machine) (s : Joint) : Choice → Joint → Prop where
  | select {t : Joint} {i tag : Nat} {q : Start} {grant : Bool} (same : t.main = s.main)
      (live : s.pool.tasks.read i = some (.live tag q))
      (free : i = 1 → Cooperative.Active s.main ∧ place Raw.machine q.ctrl.live.stack ≠ 72)
      (run : Tasks.Fire base s.pool i tag (base.dispatch q) (.running t.pool)) :
      Event p b budget base s (.select i grant) t
  | signal {i : Nat} {t : Joint} (notice : Signalled p b base s i t) :
      Event p b budget base s (.signal i) t
  | park {now : Nat} {t : Joint} (checked : sleep p budget s now = some t)
      (slept : Slept p budget s t) : Event p b budget base s (.park now) t
  | wake {q u : Start} {x : Raw.Full.Value} (live : s.pool.tasks.read 1 = some (.live 10 q)) (sent : s.main.wake = some x)
      (code : Positive.Retried p budget q x u) :
      Event p b budget base s .wake ⟨s.pool.resume 1 10 u,{s.main with wake := none}⟩

variable {k : Choice} {ks : List Choice}

theorem taken (law : Origins p b base) (ok : step p b budget base s k = some t) :
    Event p b budget base s k t := by
  cases k with
  | select i yes =>
    obtain ⟨same,tag,q,live,free,fire⟩ := ordinary law ok
    exact .select same live free fire
  | signal => exact .signal (signalled ok)
  | park => exact .park ok (slept ok)
  | wake =>
    obtain ⟨q,u,x,live,sent,code,h,j,_⟩ := resumed ok
    have eq : t = ⟨s.pool.resume 1 10 u,{s.main with wake := none}⟩ := by
      cases t
      simp only [Joint.mk.injEq]
      exact ⟨h,j⟩
    rw [eq]
    exact .wake live sent code

inductive Trace (p : Schema.Program) (b budget : Raw.Budget) (base : Mutex.Machine) :
    Joint → List Choice → Joint → Prop where
  | done {s : Joint} : Trace p b budget base s [] s
  | move {s t u : Joint} {k : Choice} {ks : List Choice} (used : step p b budget base s k = some t)
      (first : Event p b budget base s k t) (tail : Trace p b budget base t ks u) :
      Trace p b budget base s (k::ks) u

theorem played (law : Origins p b base) (ok : play p b budget base s ks = some t) :
    Trace p b budget base s ks t := by
  induction ks generalizing s with
  | nil =>
    cases ok
    exact .done
  | cons k ks ih =>
    rw [play] at ok
    obtain ⟨v,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact .move hit (taken law hit) (ih rest)

theorem stopped (wait : s.main.wait = .park none)
    (go : step p b budget base s k = some t) :
    (∃ i grant, k = .select i grant ∧ i ≠ 1) ∨ ∃ i, k = .signal i := by
  cases k with
  | select i yes =>
    refine .inl ⟨i,yes,rfl,?_⟩
    rintro rfl
    rw [step,(blocked (budget := budget) (now := 0) wait).1] at go
    contradiction
  | signal i => exact .inr ⟨i,rfl⟩
  | park => rw [step,(blocked (p := p) (base := base) (b := b) (yes := false) wait).2.2] at go;contradiction
  | wake => rw [step,(blocked (p := p) (base := base) (b := b) (yes := false) (now := 0) wait).2.1] at go;contradiction


theorem Trace.replay (run : Trace p b budget base s ks t) : play p b budget base s ks = some t := by
  induction run with
  | done => rfl
  | move used _ _ ih => simp [play,used,ih]

def quiet : Choice → Bool
  | .signal _ => false
  | _ => true

theorem Trace.waiting (run : Trace p b budget base s ks t)
    (sleeping : s.main.wait = .park none) (silent : ks.all quiet = true)
    (prior : 1 < s.pool.tasks.next) (live : s.pool.tasks.read 1 = some (.live 10 w)) :
    t.main = s.main ∧ 1 < t.pool.tasks.next ∧ t.pool.tasks.read 1 = some (.live 10 w) := by
  induction run with
  | done => exact ⟨rfl,prior,live⟩
  | @move s u t k ks used first _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at silent
    obtain ⟨no,rest⟩ := silent
    rcases stopped sleeping used with ⟨i,grant,rfl,ne⟩|⟨i,rfl⟩
    · cases first with
      | select same _ _ fire =>
        obtain ⟨larger,keep⟩ := Duration.frame prior (Ne.symm ne) fire
        have valid : u.pool.tasks.read 1 = some (.live 10 w) := by
          rcases keep with eq|⟨_,_,_,before⟩
          · exact eq.trans live
          cases Option.some.inj (live.symm.trans before)
        obtain ⟨endAt,more,held⟩ := ih (same ▸ sleeping) rest larger valid
        exact ⟨endAt.trans same,more,held⟩
    contradiction

#print axioms Trace.replay
#print axioms Trace.waiting
#print axioms taken
#print axioms played
#print axioms stopped
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
