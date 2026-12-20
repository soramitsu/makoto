import RetailPublication

/-! Full trace noninterference for the guarded interpreter, including
early faults. Matching just the values read on the first execution
suffices. Arbitrary register and private-storage differences are allowed.
The proof is independent of a particular trajectory, successful decode,
and initial values of the controls. It applies to this interpreter and
its byte-level preflight, not to timing, speculative or external events. -/
namespace NiuePay.OperationalTrace
open SegmentReplay (View run)
open OperationalMachine OperationalEffects
open OperationalStep (MemoryEvent Normal)
open OperationalNormal (check complete)
open OperationalGuard (Probe guarded probes accepts)
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Result := Outcome CPU

def Same (x y : Banks) (left right : Result) : Prop :=
  left.1 = right.1 ∧ ((left.2 = none ∧ right.2 = none) ∨
    ∃ v, left.2 = some ⟨v,x⟩ ∧ right.2 = some ⟨v,y⟩)

def Matches (y : Banks) (log : List Event) : Prop :=
  ∀ k n, Event.read k n ∈ log → y.read k = n

def Reports (x : Banks) (log : List Event) : Prop :=
  ∀ k n, Event.read k n ∈ log → ∃ p : Probe, k = p.root ∧ x.read k = n

def Predict (x y : Banks) (left right : Result) : Prop :=
  Reports x left.1 ∧ (Matches y left.1 → Same x y left right)

def prepend (e : Event) (r : Result) : Result := (e::r.1,r.2)
def abort : Result := ([],none)

variable {x y : Banks} {l r : Result}

private theorem fault (x y : Banks) : Predict x y abort abort :=
  ⟨fun _ _ h => (by cases h),fun _ => ⟨rfl,.inl ⟨rfl,rfl⟩⟩⟩

private theorem finish (x y : Banks) (v : View) :
    Predict x y ([],some ⟨v,x⟩) ([],some ⟨v,y⟩) :=
  ⟨fun _ _ h => (by cases h),fun _ => ⟨rfl,.inr ⟨v,rfl,rfl⟩⟩⟩

private theorem cons {e : Event} (silent : ∀ k n, Event.read k n ≠ e)
    (ih : Predict x y l r) : Predict x y (prepend e l) (prepend e r) := by
  constructor
  · intro k n h
    exact ih.1 k n ((List.mem_cons.mp h).resolve_left (silent k n))
  · intro matchAll
    have ok := ih.2 (fun k n h => matchAll k n (List.mem_cons_of_mem e h))
    exact ⟨congrArg (List.cons e) ok.1,ok.2⟩

/-- The continuations disagree freely off the observed value. -/
private theorem demanded (p : Probe) (f g : Nat → Result)
    (ih : Predict x y (f (x.read p.root)) (g (x.read p.root))) :
    Predict x y (prepend (.read p.root (x.read p.root)) (f (x.read p.root)))
      (prepend (.read p.root (y.read p.root)) (g (y.read p.root))) := by
  constructor
  · intro k n h
    obtain eq | hit := List.mem_cons.mp h
    · cases eq; exact ⟨p,rfl,rfl⟩
    · exact ih.1 k n hit
  · intro matchAll
    have same := matchAll _ _ List.mem_cons_self
    rw [same]
    have ok := ih.2 (fun k n h => matchAll k n (List.mem_cons_of_mem _ h))
    exact ⟨congrArg (List.cons _) ok.1,ok.2⟩

theorem data (x y : Banks) (s : Slots) (log : List MemoryEvent) (endView : Option View) :
    Predict x y (execute [] (check log (complete endView)) (s,x))
      (execute [] (check log (complete endView)) (s,y)) := by
  induction log generalizing s with
  | nil =>
    cases endView with
    | none => exact fault x y
    | some v => exact finish x y {v with mem := s.v.mem}
  | cons e log ih =>
    simp only [check,execute,tick]
    cases OperationalStep.access s.v.mem e with
    | none => exact fault x y
    | some m => exact cons (e := .memory e) (fun _ _ h => by cases h) (ih (s.memory m))

private def probe (p : Probe) (ps : List Probe) (rest : Script) (s : Slots)
    (x : Banks) (n : Nat) : Result :=
  if n = p.value then
    prepend (.branch true) (execute [] (OperationalGuard.guard ps rest) (s.temp 0 n,x))
  else prepend (.branch false) abort

private theorem read (p : Probe) (ps : List Probe) (rest : Script) (s : Slots) (x : Banks) :
    execute [] (OperationalGuard.guard (p::ps) rest) (s,x) =
      prepend (.read p.root (x.read p.root)) (probe p ps rest s x (x.read p.root)) := by
  by_cases ok : x.read p.root = p.value
  · rw [OperationalGuard.guardedStep _ _ _ _ ok,ok,probe,if_pos rfl]
    rfl
  · simp [OperationalGuard.guard,execute,tick,join,Slots.file,Slots.temp,ok,probe,prepend,abort]

theorem guardedData (x y : Banks) (s : Slots) (log : List MemoryEvent) (endView : Option View)
    (ps : List Probe) :
    Predict x y (execute [] (OperationalGuard.guard ps (check log (complete endView))) (s,x))
      (execute [] (OperationalGuard.guard ps (check log (complete endView))) (s,y)) := by
  induction ps generalizing s with
  | nil => exact data _ _ _ _ _
  | cons p ps ih =>
    rw [read,read]
    apply demanded
    unfold probe
    split
    · exact cons (fun _ _ h => by cases h) (ih _)
    · exact cons (fun _ _ h => by cases h) (fault x y)

private def after (body : Normal) (v : View) (x : Banks) (n : Nat) : Result :=
  if n = 0 then afterFetch (guarded body) v x else abort

theorem step (body : Normal) (v : View) (x y : Banks) :
    Predict x y (cycle (guarded body) ⟨v,x⟩) (cycle (guarded body) ⟨v,y⟩) := by
  apply demanded (.field 27) (after body v x) (after body v y)
  unfold after
  split
  · unfold afterFetch
    cases HiddenSupport.fetch v with
    | none => exact fault _ _
    | some w =>
      simp only [guarded]
      split
      · exact guardedData _ _ _ _ _ _
      · exact fault _ _
  · exact fault _ _

private theorem compose {f g : CPU → Result} (first : Predict x y l r)
    (tail : ∀ v, Predict x y (f ⟨v,x⟩) (g ⟨v,y⟩))
    (self : Same x x l l) :
    Predict x y (join l f) (join r g) := by
  rcases self.2 with ⟨err,_⟩ | ⟨v,done,_⟩
  · simp only [join,err]
    refine ⟨first.1,?_⟩
    intro hit
    obtain ⟨logs,both⟩ := first.2 hit
    rw [err] at both
    simp at both
    rw [both]
    exact ⟨logs,.inl ⟨rfl,rfl⟩⟩
  · simp only [join,done]
    constructor
    · intro k n hit
      obtain head | rest := List.mem_append.mp hit
      · exact first.1 k n head
      · exact (tail v).1 k n rest
    · intro hit
      obtain ⟨logs,both⟩ := first.2 (fun k n h => hit k n (List.mem_append_left _ h))
      rcases both with ⟨err,_⟩ | ⟨w,yes,next⟩
      · rw [done] at err; cases err
      have vw := congrArg CPU.view (Option.some.inj (done.symm.trans yes))
      change v = w at vw
      subst w
      rw [next]
      have result := (tail v).2 (fun k n h => hit k n (List.mem_append_right _ h))
      refine ⟨?_,result.2⟩
      dsimp only
      rw [logs,result.1]

theorem many (body : Normal) (n : Nat) (v : View) (x y : Banks) :
    Predict x y (executeMany (guarded body) n ⟨v,x⟩) (executeMany (guarded body) n ⟨v,y⟩) := by
  induction n generalizing v with
  | zero => exact finish x y v
  | succ n ih =>
    rw [executeMany,executeMany]
    have first := step body v x x
    exact compose (step body v x y) ih (first.2 (fun k value h => (first.1 k value h).choose_spec.2))

/-- Equality at the dynamically read cells is necessary and sufficient
for identical logs and outcomes. This includes hidden read values in
the observer, not just the less discriminating output-byte projection. -/
theorem equivalent (body : Normal) (n : Nat) (v : View) (x y : Banks) :
    Matches y (executeMany (guarded body) n ⟨v,x⟩).1 ↔
    Same x y (executeMany (guarded body) n ⟨v,x⟩) (executeMany (guarded body) n ⟨v,y⟩) := by
  refine ⟨(many body n v x y).2,?_⟩
  intro same k value hit
  rw [same.1] at hit
  obtain ⟨_,_,eq⟩ := (many body n v y y).1 k value hit
  exact eq

theorem independent (body : Normal) (n : Nat) (v : View) (agree : ∀ p : Probe,
    x.read p.root = y.read p.root) :
    Same x y (executeMany (guarded body) n ⟨v,x⟩) (executeMany (guarded body) n ⟨v,y⟩) := by
  have predicts := many body n v x y
  apply predicts.2
  intro k value hit
  obtain ⟨p,rfl,same⟩ := predicts.1 k value hit
  exact (agree p).symm.trans same

theorem retail (n : Nat) (v : View) (agree : ∀ p : Probe, x.read p.root = y.read p.root) :
    let prog := RetailPublication.program
    (executeMany prog n ⟨v,x⟩).1 = (executeMany prog n ⟨v,y⟩).1 ∧
    (run (machine prog) n ⟨v,x⟩).map CPU.view =
      (run (machine prog) n ⟨v,y⟩).map CPU.view := by
  have h := independent RetailISA.normal n v agree
  refine ⟨h.1,?_⟩
  dsimp only [RetailPublication.program]
  rw [← (steps _ _ _).1,← (steps _ _ _).1]
  rcases h.2 with ⟨l,r⟩ | ⟨_,l,r⟩ <;> rw [l,r] <;> rfl

#print axioms data
#print axioms guardedData
#print axioms step
#print axioms many
#print axioms equivalent
#print axioms independent
#print axioms retail
end NiuePay.OperationalTrace
