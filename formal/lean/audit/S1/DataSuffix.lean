import DataRun

/-! A second data driver consumes remaining statement lists. It receives
    only the stores and controls, with no branch or PC trace to follow. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

theorem assigned {s t : Store} {q : Place} {v : Value} (ok : assign s q v = some t) :
    ∃ owner path old next, locate s q = some (owner,path,old) ∧ old.owners = [] ∧
      t.locals[q.localId]? = some next ∧ get path next = some v ∧
      patch path owner.physical v = some next.physical ∧
      (∀ i, i ≠ q.localId → t.locals[i]? = s.locals[i]?) := by
  simp only [assign,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨owner,path,old⟩,found,_,valid,z,changed,_,inside,rfl⟩ := ok
  have clean : v.live = true ∧ old.owners = [] := by simpa [guard] using valid
  have bound : q.localId < s.locals.length := by simpa [guard] using inside
  obtain ⟨after,phys⟩ := updated changed
  rw [livePhysical v clean.1] at phys
  refine ⟨owner,path,old,z,found,clean.2,?_,after,phys,?_⟩
  · simp [bound]
  · intro i ne
    simp [Ne.symm ne]

def suffixEffect (f : Func) (s : Store) : Spine Block → X Change
  | .block (stmt::_) :: _ => perform f s stmt.kind
  | .block [] :: _ => .ok {data := s}
  | .loop l .head _ :: _ => branch s l.cond
  | .loop .. :: _ => .ok {data := s}
  | [] => .error .invalid

def suffixSite : Spine Block → Nat
  | .block (stmt::_) :: _ => stmt.site
  | .loop l .. :: _ => l.site
  | _ => 0

theorem fetching (f : Func) (s : Store) (k : Spine Window) :
    suffixEffect f s (k.map (eraseCont machine)) = effect f s k ∧
    suffixSite (k.map (eraseCont machine)) = site k := by
  cases k with
  | nil => exact ⟨rfl,rfl⟩
  | cons a k =>
    cases a with
    | loop l ph first => cases ph <;> exact ⟨rfl,rfl⟩
    | block w =>
      by_cases pos : w.pc < w.body.length
      · simp only [List.map_cons,eraseCont,machine]
        rw [List.drop_eq_getElem_cons pos]
        simp [suffixEffect,suffixSite,effect,site,pos]
      · simp [eraseCont,machine,List.drop_of_length_le (Nat.le_of_not_lt pos),suffixEffect,
          suffixSite,effect,site,pos]

abbrev Observation := Except (Failure × Nat × Nat)
  (Config Block × Store × Value × List Advice × List Store)

def project : Outcome → Observation
  | .success out => .ok (erase machine out.state,out.memory,out.value,out.choices,out.history)
  | .rejected why i ticks => .error (why,i,ticks)

def prepend (d : Change) : Observation → Observation
  | .ok (s,t,v,choices,history) => .ok (s,t,v,answer d :: choices,d.data :: history)
  | .error e => .error e

theorem before (d : Change) (out : Outcome) :
    project (out.before d) = prepend d (project out) := by cases out <;> rfl

variable (p : Program) (f : Func) (b : Budget)

def execute : Nat → Config Block → Store → Observation
  | 0,c,_ => .error (.limit,suffixSite c.live.stack,c.ticks)
  | n+1,c,s =>
    let bad := fun e => Except.error (e,suffixSite c.live.stack,c.ticks+1)
    match suffixEffect f s c.live.stack with
    | .error why => bad why
    | .ok d =>
      let e := step source p b (answer d) c
      if typed p f d.data then
        match e.status,d.result with
        | .running,none => prepend d (execute n e.state d.data)
        | .returned,some v =>
          if closed p f d.data v then .ok (e.state,d.data,v,[answer d],[d.data])
          else bad .invalid
        | _,_ => bad .trapped
      else bad .invalid

theorem simulation (n : Nat) (c : Config Window) (s : Store) :
    project (drive p f b n c s) = execute p f b n (erase machine c) s := by
  induction n generalizing c s with
  | zero =>
    simp only [drive,project,execute,show (erase machine c).live.stack =
      c.live.stack.map (eraseCont machine) from rfl,(fetching f s c.live.stack).2]
    rfl
  | succ n ih =>
    obtain ⟨access,position⟩ := fetching f s c.live.stack
    rw [drive,execute]
    simp only [show (erase machine c).live.stack = c.live.stack.map (eraseCont machine) from rfl,
      access,position,← Raw.simulation machine,observe]
    cases h : effect f s c.live.stack with
    | error => rfl
    | ok d =>
      dsimp only
      split
      · cases (step machine p b (answer d) c).status <;> cases d.result <;> try rfl
        · exact (before d _).trans (congrArg (prepend d) (ih _ _))
        · simp only
          split <;> rfl
      · rfl

#print axioms assigned
#print axioms fetching
#print axioms simulation
end Makoto.S1.Raw.Data
