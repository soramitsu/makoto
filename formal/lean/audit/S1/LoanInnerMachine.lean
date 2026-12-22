import LoanInnerProof
import LoanVacancyTrace

/-! The outer machine now runs the nested interpreter on a pop. Preserve
the scalar label, the complete state after every step and the ordered
trace of calls made inside each borrowed routine. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 8000000

def perform (d : Sequence.Env) (r : Route) (o : Choice) (m : Memory) :
    Machine.Label → Option (Memory × List Event)
  | .pop e => do
    let a :: stack := m.saved | none
    guard (a.key = (e.target,e.args) ∧ a.plan.id = m.current.id)
    let (out,es) ← simulate d o.inner (d.rank a.plan.id + 1) a.plan.id m.current.frame
    let resumed ← Mixed.finish {a.plan with loans := o.outer a.plan.loans} a.base out .unit
    return (⟨⟨a.id,resumed⟩,stack⟩,es)
  | other => return (← Vacancy.perform d r o m other,[])

def next (p : Schema.Program) (d : Sequence.Env) (r : Route) (o : Choice) (c : Config) :
    Option (Machine.Label × Config × List Event) := do
  let (l,a) ← Machine.step p c.scalar
  let (m,es) ← perform d r o c.memory l
  return (l,⟨a,m⟩,es)

def run (p : Schema.Program) (d : Sequence.Env) (r : Route) (choose : Schedule)
    (c : Config) : Nat → Option (Config × List Event)
  | 0 => some (c,[])
  | k+1 => do
    let (pre,old) ← run p d r choose c k
    let (_,answer,es) ← next p d r (choose k) pre
    return (answer,old ++ es)

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {o : Choice}
  {m u : Memory} {l : Machine.Label} {c b : Config}
  {allow : Nat → Prop} {root : Active} {f : Proc} {t : Bridge.State}
  {w : Frame} {a : Machine.Config} {n j : Nat}

def SafeTrace (d : Sequence.Env) (es : List Event) := ∀ e ∈ es, ValidEvent d e

theorem perform_agrees (covered : Sequence.Covers d) (h : Effect d r l m u) :
    ∃ es, SafeTrace d es ∧ ∀ o, Allowed o →
      perform d r o (Vacancy.shadow m) l =
        (Vacancy.perform d r o (Vacancy.shadow m) l).map (fun v => (v,es)) := by
  cases h with
  | silent => exact ⟨[],by simp [SafeTrace],fun _ _ => rfl⟩
  | push _ _ _ _ _ =>
    refine ⟨[],by simp [SafeTrace],fun _ _ => ?_⟩
    simp [perform,Option.map_eq_bind]
    rfl
  | @pop e i s q f g stack a out t _ _ target _ _ start _ _ _ _ =>
    obtain ⟨reply,es,final,safe,execute⟩ := success covered target start (Nat.lt_succ_self _)
    refine ⟨es,safe,fun order ok => ?_⟩
    have logical := final.replay target ok.1 (Nat.lt_succ_self _)
    simp [perform,Vacancy.perform,act,Vacancy.shadow,Vacancy.held,guard,
      execute _ ok.1,logical,Option.map_eq_bind]
    rw [Option.bind_assoc]
    rfl

theorem edge (covered : Sequence.Covers d) (h : Edge p d r c l b) :
    ∃ es, SafeTrace d es ∧ ∀ o, Allowed o →
      next p d r o (Vacancy.physical c) = some (l,Vacancy.physical b,es) := by
  obtain ⟨es,good,observed⟩ := perform_agrees covered h.memory
  refine ⟨es,good,fun order ok => ?_⟩
  have ran := h.orders _ ok
  simp only [step,h.scalar,bind,Option.bind_some] at ran
  obtain ⟨z,actOk,tail⟩ := Option.bind_eq_some_iff.mp ran
  have eq : z = b.memory := by
    have same : some (l,Config.mk b.scalar z) = some (l,b) := tail
    exact congrArg Config.memory (Prod.mk.inj (Option.some.inj same)).2
  subst z
  simp [next,Vacancy.physical,h.scalar,observed _ ok,Vacancy.action h.memory ok,actOk]

theorem on_path (covered : Sequence.Covers d) (h : Total p d r allow root f a t n w)
    (path : Prefix p d r (initial a root) j c) :
    ∃ es, SafeTrace d es ∧ ∀ choose, Permitted choose →
      run p d r choose (initial a root) j = some (Vacancy.physical c,es) := by
  induction path with
  | nil => exact ⟨[],by simp [SafeTrace],fun _ _ => rfl⟩
  | @snoc k prev current label order before allowed st ih =>
    obtain ⟨prevEvents,ok,prevRun⟩ := ih
    obtain ⟨more,good,take⟩ := edge covered (h.every before allowed st)
    refine ⟨prevEvents ++ more,?_,fun choose legal => ?_⟩
    · intro e mem
      rcases List.mem_append.mp mem with l | r
      · exact ok e l
      exact good e r
    simp [run,prevRun choose legal,take _ (legal k)]

theorem complete (covered : Sequence.Covers d) (h : Total p d r allow root f a t n w) :
    ∃ es, SafeTrace d es ∧ ∀ choose, Permitted choose →
      run p d r choose (initial a root) n = some (last root t w,es) ∧
      ∀ j > n, run p d r choose (initial a root) j = none := by
  obtain ⟨es,good,exec⟩ := on_path covered h h.complete
  refine ⟨es,good,fun choose legal => ⟨exec choose legal,?_⟩⟩
  intro k later
  induction k with
  | zero => omega
  | succ k ih =>
    rw [run]
    by_cases eq : k = n
    · subst k
      rw [exec choose legal]
      rfl
    rw [ih (by omega)]
    rfl

theorem earlier (path : Prefix p d r c n b) (le : j ≤ n) :
    ∃ z, Prefix p d r c j z := by
  induction path with
  | nil =>
    have h : j = 0 := by omega
    subst j
    exact ⟨_,.nil⟩
  | @snoc k prev current label order before ok step ih =>
    by_cases eq : j = k+1
    · subst j; exact ⟨_,.snoc before ok step⟩
    exact ih (by omega)

theorem agrees_at (covered : Sequence.Covers d) (h : Total p d r allow root f a t n w)
    (j : Nat) :
    ∃ es, SafeTrace d es ∧ ∀ choose, Permitted choose →
      run p d r choose (initial a root) j =
        (Vacancy.execute p d r choose (initial a root) j).map (fun v => (v,es)) := by
  cases seen : follow p d r (fun _ => plain) (initial a root) j with
  | none =>
    have no : ∀ choose, Permitted choose → follow p d r choose (initial a root) j = none := by
      intro choose legal
      cases ran : follow p d r choose (initial a root) j with
      | none => rfl
      | some c =>
        have again := h.repeat (fun _ => ordinary) (chosen legal ran)
        rw [seen] at again
        contradiction
    have late : n < j := by
      apply Classical.byContradiction
      intro hj
      obtain ⟨c,hc⟩ := earlier h.complete (Nat.le_of_not_lt hj)
      have again := h.repeat (fun _ => ordinary) hc
      rw [seen] at again
      contradiction
    obtain ⟨_,_,all⟩ := complete covered h
    exact ⟨[],by simp [SafeTrace],fun choose legal => by
      rw [(all choose legal).2 j late,Vacancy.follows h legal,no choose legal]; rfl⟩
  | some z =>
    have path := chosen (fun _ => ordinary) seen
    obtain ⟨es,good,runAll⟩ := on_path covered h path
    refine ⟨es,good,fun choose legal => ?_⟩
    rw [runAll choose legal,Vacancy.follows h legal,h.repeat legal path]
    rfl

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
