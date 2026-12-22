import DataConserve

/-! No external branch policy or advice stream is passed into the driver.
    Every decision comes from the reached slots. Retired and live owners are conserved
    by each primitive, independently of the execution checker. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

structure Answer where
  state : Config Window
  memory : Store
  value : Value
  choices : List Advice
  history : List Store

inductive Outcome where
  | success (out : Answer)
  | rejected (why : Failure) (site ticks : Nat)

def answer (c : Change) : Advice := {condition := c.decision}

def Outcome.before (d : Change) : Outcome → Outcome
  | .success q => .success {q with choices := answer d :: q.choices, history := d.data :: q.history}
  | .rejected why i n => .rejected why i n

def policy : Policy :=
  ⟨fun _ => [{condition := true},{condition := false}],fun c => c.saved.isEmpty⟩

def valid (p : Program) (f : Func) (s t : Store) : Prop :=
  typed p f t = true ∧ t.inventory.Perm s.inventory ∧ t.inventory.Nodup ∧ s.retired <:+ t.retired

def closed (p : Program) (f : Func) (t : Store) (v : Value) : Prop :=
  t.ids = [] ∧ v.owners = [] ∧ v.live = true ∧ fits p false 64 f.ret v = true

instance (p : Program) (f : Func) (t : Store) (v : Value) : Decidable (closed p f t v) := by
  unfold closed
  infer_instance

def site (k : Spine Window) :=
  match k with
  | .block w :: _ => ((w.body[w.pc]?).map Stmt.site).getD 0
  | .loop l .. :: _ => l.site
  | [] => 0

variable (p : Program) (f : Func) (b : Budget)

def drive : Nat → Config Window → Store → Outcome
  | 0,c,_ => .rejected .limit (site c.live.stack) c.ticks
  | n+1,c,s =>
    let bad := fun e => Outcome.rejected e (site c.live.stack) (c.ticks+1)
    match effect f s c.live.stack with
    | .error why => bad why
    | .ok d =>
      let event := step machine p b (answer d) c
      if typed p f d.data then
        match event.status,d.result with
        | .running,none => (drive n event.state d.data).before d
        | .returned,some v =>
          if closed p f d.data v then .success ⟨event.state,d.data,v,[answer d],[d.data]⟩
          else bad .invalid
        | _,_ => bad .trapped
      else bad .invalid

def Correct (c : Config Window) (s : Store) (out : Answer) :=
  permitted machine p b policy c out.choices ∧
  run machine p b c out.choices = (.returned,out.state) ∧
  out.choices.length = out.history.length ∧
  closed p f out.memory out.value ∧ out.memory ∈ out.history ∧
  ∀ t ∈ out.history, valid p f s t

variable {p f b} {c : Config Window} {s : Store} {n : Nat} {out : Answer}

theorem composed {t u : Store} (a : valid p f s t) (z : valid p f t u) : valid p f s u :=
  ⟨z.1,z.2.1.trans a.2.1,z.2.2.1,a.2.2.2.trans z.2.2.2⟩

theorem admitted (d : Change) : answer d ∈ policy.choices (erase machine c) := by
  cases yes : d.decision <;> simp [answer,policy,yes]

theorem last {d : Change} {v : Value} {e : Config Window}
    (status : (step machine p b (answer d) c).status = .returned)
    (control : (step machine p b (answer d) c).state = e)
    (next : valid p f s d.data) (endOk : closed p f d.data v) :
    Correct p f b c s ⟨e,d.data,v,[answer d],[d.data]⟩ := by
  refine ⟨?_,?_,rfl,endOk,by simp,?_⟩
  · simp [permitted,admitted]
  · simp [run,status,continuing,control]
  · simpa

theorem cons {d : Change}
    (status : (step machine p b (answer d) c).status = .running)
    (next : valid p f s d.data)
    (rest : Correct p f b (step machine p b (answer d) c).state d.data out) :
    Correct p f b c s {out with choices := answer d :: out.choices, history := d.data :: out.history} := by
  obtain ⟨perm,ran,len,done,mem,all⟩ := rest
  refine ⟨?_,?_,by simp [len],done,by simp [mem],?_⟩
  · exact ⟨admitted d,fun _ => perm⟩
  · simp [run,status,continuing,ran]
  · intro t seen
    rcases List.mem_cons.mp seen with rfl|after
    · exact next
    · exact composed next (all t after)

theorem checkedStep {d : Change} (effectOk : effect f s c.live.stack = .ok d)
    (distinct : s.inventory.Nodup) (shapes : typed p f d.data = true)
    (free : emitted d.result = []) : valid p f s d.data := by
  obtain ⟨perm,older⟩ := conservesInventory effectOk free
  exact ⟨shapes,perm,perm.symm.nodup distinct,older⟩

theorem correct (distinct : s.inventory.Nodup) (ok : drive p f b n c s = .success out) : Correct p f b c s out := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i d effectOk
    split at ok <;> try contradiction
    rename_i shapes
    split at ok <;> try contradiction
    · rename_i status none
      have next := checkedStep effectOk distinct shapes (by simp [none,emitted])
      cases rest : drive p f b n (step machine p b (answer d) c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        exact cons status next (ih next.2.2.1 rest)
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i accepted
      have next := checkedStep effectOk distinct shapes (by rw [val]; exact accepted.2.1)
      cases ok
      exact last status rfl next accepted

#print axioms checkedStep
#print axioms composed
#print axioms correct
end Makoto.S1.Raw.Data
