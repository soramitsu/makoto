import RawRun

/-! One driver for any deterministic primitive interpreter and any program
    cursor. The primitive never sees the continuation. Its reply supplies the
    whole advice for one control step. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

structure Reply (S V : Type) where
  data : S
  advice : Advice := {}
  result : Option V := none

/-- `shape` is tested after every effect and `finish` at the return. Both
    are decided from the reached store. The three lists are its ownership. -/
structure Engine (S V E : Type) where
  perform : Program → Func → S → StmtKind → Except E (Reply S V)
  branch : S → Operand → Except E (Reply S V)
  shape : Program → Func → S → Bool
  finish : Program → Func → S → V → Bool
  owned : S → List Nat
  gone : S → List Nat
  held : V → List Nat
  invalid : E
  limit : E
  stuck : E

structure Answer (C S V : Type) where
  state : Config C
  memory : S
  value : V
  choices : List Advice
  history : List S

inductive Outcome (C S V E : Type) where
  | success (out : Answer C S V)
  | rejected (why : E) (site ticks : Nat)

variable {C S V E : Type}

def Outcome.before (d : Reply S V) : Outcome C S V E → Outcome C S V E
  | .success q => .success {q with choices := d.advice :: q.choices, history := d.data :: q.history}
  | .rejected e i n => .rejected e i n

/-- The two answers of a condition, or one answer for each written arm. -/
def policy : Policy where
  choices c := match c.live.stack with
    | .block (s::_)::_ => match s.kind with
      | .Switch _ arms => (List.range arms.length).map fun i => {arm := i}
      | _ => [{condition := true},{condition := false}]
    | _ => [{condition := true},{condition := false}]
  post c := c.saved.isEmpty

variable (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)

def effectAt (s : S) : Spine C → Except E (Reply S V)
  | .block c :: _ => match cur.fetch c with
    | some (stmt,_) => m.perform p f s stmt.kind
    | none => .ok {data := s}
  | .loop l .head _ :: _ => m.branch s l.cond
  | .loop .. :: _ => .ok {data := s}
  | [] => .error m.invalid

def place : Spine C → Nat
  | .block c :: _ => ((cur.fetch c).map (·.1.site)).getD 0
  | .loop l .. :: _ => l.site
  | [] => 0

/-- The next instruction or loop entry would exceed the step budget. -/
def spent (c : Config C) : Bool :=
  match c.live.stack with
  | .block x :: _ => (cur.fetch x).isSome && decide (b.steps ≤ c.ticks)
  | .loop _ .top _ :: _ => decide (b.steps ≤ c.ticks)
  | _ => false

def drive : Nat → Config C → S → Outcome C S V E
  | 0,c,_ => .rejected m.limit (place cur c.live.stack) c.ticks
  | n+1,c,s =>
    let bad := fun e => Outcome.rejected e (place cur c.live.stack) (c.ticks+1)
    if spent cur b c then bad m.limit else
    match effectAt cur m p f s c.live.stack with
    | .error e => bad e
    | .ok d =>
      let event := step cur p b d.advice c
      if m.shape p f d.data then
        match event.status,d.result with
        | .running,none => (drive n event.state d.data).before d
        | .returned,some v =>
          if m.finish p f d.data v then .success ⟨event.state,d.data,v,[d.advice],[d.data]⟩
          else bad m.invalid
        | _,_ => bad m.stuck
      else bad m.invalid

def emitted (m : Engine S V E) : Option V → List Nat
  | some v => m.held v
  | none => []

def Engine.books (m : Engine S V E) (s : S) := m.gone s ++ m.owned s

def Kept (m : Engine S V E) (s : S) (d : Reply S V) :=
  (∀ a, (m.books d.data).count a + (emitted m d.result).count a = (m.books s).count a) ∧
    m.gone s <:+ m.gone d.data

def Listed (d : Reply S V) : StmtKind → Prop
  | .Switch _ arms => ∃ i, i < arms.length ∧ d.advice = {arm := i}
  | _ => ∃ c, d.advice = {condition := c}

/-- What an ownership theorem needs from the primitives. -/
structure Lawful (m : Engine S V E) : Prop where
  keeps : ∀ p f s k d, m.perform p f s k = .ok d → Kept m s d
  tests : ∀ s c d, m.branch s c = .ok d → Kept m s d ∧ ∃ x, d.advice = {condition := x}
  lists : ∀ p f s k d, m.perform p f s k = .ok d → Listed d k

/-- A reached store has the same identities as `s`, without repetition, and
    nothing that was retired has come back. -/
def valid (s t : S) : Prop :=
  m.shape p f t = true ∧ (m.books t).Perm (m.books s) ∧ (m.books t).Nodup ∧ m.gone s <:+ m.gone t

/-- The final store together with the returned value. -/
def final (s t : S) (v : V) : Prop :=
  m.shape p f t = true ∧ m.finish p f t v = true ∧ (m.held v ++ m.books t).Perm (m.books s) ∧
    (m.held v ++ m.books t).Nodup ∧ m.gone s <:+ m.gone t

def Correct (c : Config C) (s : S) (out : Answer C S V) :=
  permitted cur p b policy c out.choices ∧
  run cur p b c out.choices = (.returned,out.state) ∧
  out.choices.length = out.history.length ∧
  final m p f s out.memory out.value ∧
  ∃ cuts, out.history = cuts ++ [out.memory] ∧ ∀ t ∈ cuts, valid m p f s t

variable {cur m p f b} {c : Config C} {s t u : S} {v : V} {n : Nat} {d : Reply S V}
variable {out : Answer C S V}

theorem composed (a : valid m p f s t) (z : valid m p f t u) : valid m p f s u :=
  ⟨z.1,z.2.1.trans a.2.1,z.2.2.1,a.2.2.2.trans z.2.2.2⟩

theorem ended (a : valid m p f s t) (z : final m p f t u v) : final m p f s u v :=
  ⟨z.1,z.2.1,z.2.2.1.trans a.2.1,z.2.2.2.1,a.2.2.2.trans z.2.2.2.2⟩

theorem admits (law : Lawful m) (ok : effectAt cur m p f s c.live.stack = .ok d) :
    d.advice ∈ policy.choices (erase cur c) := by
  have plain : ∀ x, ({condition := x} : Advice) ∈
      [{condition := true},({condition := false} : Advice)] := by
    intro x; cases x <;> simp
  simp only [policy,erase,eraseFrame]
  cases k : c.live.stack with
  | nil => rw [k] at ok; contradiction
  | cons x rest =>
    rw [k] at ok
    cases x with
    | loop l phase first =>
      cases phase <;> simp only [effectAt] at ok <;> simp only [List.map_cons,eraseCont]
      case head => obtain ⟨_,x,eq⟩ := law.tests _ _ _ ok; rw [eq]; exact plain x
      all_goals cases ok; exact plain false
    | block w =>
      have view := cur.current w
      simp only [effectAt] at ok
      cases got : cur.fetch w with
      | none =>
        rw [got] at ok view
        have tail : cur.rest w = [] := by
          cases h : cur.rest w <;> simp_all [uncons]
        cases ok
        simp only [List.map_cons,eraseCont,tail]
        exact plain false
      | some pair =>
        obtain ⟨stmt,after⟩ := pair
        rw [got] at ok view
        have tail : cur.rest w = stmt :: cur.rest after := by
          cases h : cur.rest w <;> simp_all [uncons]
        simp only [List.map_cons,eraseCont,tail]
        have listed := law.lists _ _ _ _ _ ok
        cases kind : stmt.kind <;> simp only [kind,Listed] at listed ⊢
        case Switch arms =>
          obtain ⟨i,lt,eq⟩ := listed
          exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,eq.symm⟩
        all_goals obtain ⟨x,eq⟩ := listed; rw [eq]; exact plain x

theorem keeps (law : Lawful m) {k : Spine C} (ok : effectAt cur m p f s k = .ok d) : Kept m s d := by
  have same : ∀ s, Kept m s {data := s} := fun s => ⟨by simp [emitted],List.suffix_refl _⟩
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact law.keeps _ _ _ _ _ ok
    · cases ok; exact same _
  · exact (law.tests _ _ _ ok).1
  · cases ok; exact same _

theorem balanced (kept : Kept m s d) :
    (emitted m d.result ++ m.books d.data).Perm (m.books s) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_append,Nat.add_comm]
  exact kept.1 i

theorem checkedStep (kept : Kept m s d) (distinct : (m.books s).Nodup)
    (shapes : m.shape p f d.data = true) (free : d.result = none) : valid m p f s d.data := by
  have perm := balanced kept
  rw [free] at perm
  exact ⟨shapes,perm,perm.symm.nodup distinct,kept.2⟩

theorem correct (law : Lawful m) (distinct : (m.books s).Nodup)
    (ok : drive cur m p f b n c s = .success out) : Correct cur m p f b c s out := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have allowed := admits law effectOk
    have kept := keeps law effectOk
    split at ok <;> try contradiction
    rename_i shapes
    split at ok <;> try contradiction
    · rename_i status none
      have next := checkedStep kept distinct shapes none
      cases rest : drive cur m p f b n (step cur p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        obtain ⟨perm,ran,len,done,cuts,split,all⟩ := ih next.2.2.1 rest
        refine ⟨⟨allowed,fun _ => perm⟩,by simp [run,status,continuing,ran],by simp [len],
          ended next done,d.data::cuts,by simp [split],?_⟩
        intro t seen
        rcases List.mem_cons.mp seen with rfl | after
        · exact next
        · exact composed next (all t after)
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i accepted
      cases ok
      have perm := balanced kept
      rw [val] at perm
      exact ⟨⟨allowed,by simp [status,continuing]⟩,by simp [run,status,continuing],rfl,
        ⟨shapes,accepted,perm,perm.symm.nodup distinct,kept.2⟩,[],rfl,by simp⟩

/-! The instruction cursor and the remaining statement lists compute the
    same outcome, including every fault, site and tick count. -/

def project : Outcome C S V E → Outcome Block S V E
  | .success out => .success ⟨erase cur out.state,out.memory,out.value,out.choices,out.history⟩
  | .rejected e i n => .rejected e i n

theorem fetching (s : S) (k : Spine C) :
    effectAt source m p f s (k.map (eraseCont cur)) = effectAt cur m p f s k ∧
    place source (k.map (eraseCont cur)) = place cur k := by
  cases k with
  | nil => exact ⟨rfl,rfl⟩
  | cons a k =>
    cases a with
    | loop l ph first => cases ph <;> exact ⟨rfl,rfl⟩
    | block w =>
      have view := cur.current w
      simp only [List.map_cons,eraseCont,effectAt,place,source]
      rw [← view]
      cases cur.fetch w <;> exact ⟨rfl,rfl⟩

theorem spending (c : Config C) : spent source b (erase cur c) = spent cur b c := by
  simp only [spent,erase,eraseFrame]
  cases c.live.stack with
  | nil => rfl
  | cons a k =>
    cases a with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      have view := cur.current w
      simp only [List.map_cons,eraseCont,source]
      rw [← view]
      cases cur.fetch w <;> rfl

theorem simulates (n : Nat) (c : Config C) (s : S) :
    project (cur := cur) (drive cur m p f b n c s) = drive source m p f b n (erase cur c) s := by
  induction n generalizing c s with
  | zero =>
    simp only [drive,project,show (erase cur c).live.stack =
      c.live.stack.map (eraseCont cur) from rfl,(fetching (m := m) (p := p) (f := f) s c.live.stack).2]
    rfl
  | succ n ih =>
    obtain ⟨access,position⟩ := fetching (cur := cur) (m := m) (p := p) (f := f) s c.live.stack
    rw [drive,drive]
    simp only [show (erase cur c).live.stack = c.live.stack.map (eraseCont cur) from rfl,
      access,position,spending,← Raw.simulation cur,observe]
    split
    · rfl
    cases h : effectAt cur m p f s c.live.stack with
    | error => rfl
    | ok d =>
      dsimp only
      split
      · cases (step cur p b d.advice c).status <;> cases d.result <;> try rfl
        · simp only
          rw [← ih]
          cases drive cur m p f b n (step cur p b d.advice c).state d.data <;> rfl
        · simp only
          split <;> rfl
      · rfl

#print axioms admits
#print axioms correct
#print axioms simulates
end Makoto.S1.Raw.Full
