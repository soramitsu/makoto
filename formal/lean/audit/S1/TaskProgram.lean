import TaskStacks

/-!
A parent tries to spawn a worker, consumes its handle if allocation
succeeds, and returns the worker result or a fallback. The parameters
come from the bodies in TaskCore. Phases distinguish a join handle from
a returned integer, even when their numerical values happen to coincide.
-/

namespace Makoto.S1.TaskProgram

open Stacks Tasks Tasks.Rights

structure Plan where
  value : Nat
  fallback : Nat
  deriving DecidableEq

inductive Slot where
  | idle
  | attempt (id : Option Nat)
  | result (n : Nat)

def success : Slot → Bool
  | .attempt (some _) => true
  | _ => false

def read : Slot → Nat
  | .result n => n
  | _ => 0

def relation (p : Plan) : Slot → Slot → Prop
  | .idle, out => ∃ j, out = .attempt j
  | .attempt (some _), out => out = .result p.value
  | s, out => out = s

def effect (p : Plan) : Op Slot where
  run s r := ∃ t, r = .ok t ∧ relation p s t
  domain _ := True
  post := relation p
  valid := by
    intro s _
    refine ⟨?_,fun _ h => h⟩
    cases s with
    | idle => exact ⟨.attempt none,_,rfl,none,rfl⟩
    | attempt j =>
      cases j with
      | some => exact ⟨.result p.value,_,rfl,rfl⟩
      | none => exact ⟨.attempt none,_,rfl,rfl⟩
    | result n => exact ⟨.result n,_,rfl,rfl⟩

def parent (p : Plan) : Function Slot Nat where
  body := .seq (.act (effect p))
    (.branch success (.seq (.act (effect p)) (.ret read)) (.ret (fun _ => p.fallback)))
  pre := fun s => s = .idle
  post := fun _ _ v => v = p.fallback ∨ v = p.value
  total := true

def worker (p : Plan) : Function Slot Nat where
  body := .ret (fun _ => p.value)
  pre := fun s => s = .idle
  post := fun _ _ v => v = p.value
  total := true

def program (p : Plan) : Program Slot Nat where
  lookup i := if i = 0 then parent p else worker p
  order := measureOrder (fun _ => 0)

theorem goals (p : Plan) : Forward.AllGoals (program p) := by
  apply (Forward.exact _).mpr
  intro i s pre
  cases i with
  | succ => exact rfl
  | zero =>
    change s = .idle at pre
    subst s
    change wp (program p) _
      (.seq (.act (effect p))
        (.branch success (.seq (.act (effect p)) (.ret read)) (.ret (fun _ => p.fallback))))
      (returns (parent p) .idle) .idle
    rw [wp,wp]
    refine ⟨trivial,?_⟩
    intro t post
    obtain ⟨j,rfl⟩ := post
    rw [thenPost,wp]
    refine ⟨fun has => ?_,fun _ => .inl rfl⟩
    cases j with
    | none => cases has
    | some =>
      rw [wp,wp]
      refine ⟨trivial,fun u h => ?_⟩
      change u = .result p.value at h
      subst u
      exact .inr rfl

/-- The child index is one. Stacks.request reserves zero and raises this
    tag to two in both the spawn and the join. -/
def issue : Slot → Action Slot Nat Fault
  | .idle => .spawn 1 .idle .attempt
  | .attempt (some j) => .join j 1 .result
  | s => .next s

noncomputable def driver (p : Plan) : Driver Slot Nat where
  issue op s := by
    classical
    exact if op = effect p then issue s
      else if h : ∃ t, op.run s (.ok t) then .next h.choose
      else .fault ⟨0,0,"invalid-operation",1⟩
  cell _ _ := False
  wrap _ x _ := x
  worker tag v := tag = 1 → v = p.value

theorem compatible (p : Plan) : Compatible (program p) (driver p) := by
  constructor
  · rintro i v ⟨s,t,_,post⟩ rfl
    exact post
  · intro op s dom
    by_cases eq : op = effect p
    · subst op
      simp only [driver]
      cases s with
      | idle => exact ⟨rfl,⟨_,rfl,none,rfl⟩,fun j => ⟨_,rfl,some j,rfl⟩⟩
      | result => exact ⟨_,rfl,rfl⟩
      | attempt j =>
        cases j with
        | none => exact ⟨_,rfl,rfl⟩
        | some => exact fun v h => ⟨_,rfl,congrArg Slot.result (h rfl)⟩
    · have ok := (op.valid s dom).1
      simp only [driver,if_neg eq,dif_pos ok]
      exact ok.choose_spec

abbrev Frame := Stack Slot Nat

def slotRights : Slot → Ticket → Prop
  | .attempt (some i), z => z = .worker i 2
  | _, _ => False

def rights : Frame → Ticket → Prop
  | .go s _ _ | .pop s _ _ => slotRights s

inductive Fragment (p : Plan) : Code Slot Nat → Prop
  | ret (f) : Fragment p (.ret f)
  | act : Fragment p (.act (effect p))
  | seq {a b} : Fragment p a → Fragment p b → Fragment p (.seq a b)
  | branch {f a b} : Fragment p a → Fragment p b → Fragment p (.branch f a b)

def pending (p : Plan) : Kont Slot Nat → Prop
  | .root => True
  | .rest tail k => Fragment p tail ∧ pending p k
  | _ => False

def control (p : Plan) : Frame → Prop
  | .go _ c k => Fragment p c ∧ pending p k
  | .pop _ _ k => pending p k

theorem entry (p : Plan) : control p (start (program p) 0 .idle) :=
  ⟨.seq .act (.branch (.seq .act (.ret _)) (.ret _)),trivial⟩

theorem discipline (p : Plan) :
    Discipline rights (machine (program p) (driver p)) (control p) := by
  intro q safe
  change Route _ _ (dispatch _ _ q) ∧ Transfer _ _ _ (dispatch _ _ q)
  cases q with
  | pop s x k =>
    cases k with
    | root => cases x <;> exact ⟨trivial,trivial⟩
    | rest tail k =>
      obtain ⟨tailOK,kOK⟩ := safe
      cases x with
      | next => exact ⟨⟨tailOK,kOK⟩,fun _ h => h⟩
      | _ => exact ⟨kOK,fun _ h => h⟩
    | _ => exact False.elim safe
  | go s c k =>
    obtain ⟨head,kOK⟩ := safe
    cases head with
    | ret => exact ⟨kOK,fun _ h => h⟩
    | seq first rest => exact ⟨⟨first,rest,kOK⟩,fun _ h => h⟩
    | @branch f a b yes no =>
      rw [dispatch]
      split
      · exact ⟨⟨yes,kOK⟩,fun _ h => h⟩
      · exact ⟨⟨no,kOK⟩,fun _ h => h⟩
    | act =>
      rw [dispatch]
      simp only [driver]
      cases s with
      | idle =>
        exact ⟨⟨⟨.ret _,trivial⟩,fun _ => kOK⟩,
          (fun _ h => h),(fun _ h => h),fun _ _ =>
            ⟨(fun _ h => Or.inr h),fun _ _ _ h => False.elim h⟩⟩
      | result => exact ⟨kOK,fun _ h => h⟩
      | attempt j =>
        cases j with
        | none => exact ⟨kOK,fun _ h => h⟩
        | some => exact ⟨fun _ => kOK,rfl,fun _ _ h => False.elim h⟩

noncomputable def model (p : Plan) := machine (program p) (driver p)

def boot (p : Plan) := initial (V := Nat) (F := Fault) 0 (start (program p) 0 .idle)

def properties (p : Plan) :=
  Complete rights (model p) (spec (program p) (driver p) (inputResult (program p) 0 .idle)) 0

theorem execution (p : Plan) {out : State Frame Nat Fault} (run : Reachable (model p) (boot p) out) :
    properties p out :=
  scheduled_progress (p := program p) (id := 0) (s := Slot.idle) (goals p) (compatible p)
    (show ((program p).lookup 0).pre .idle from rfl)
    (discipline p) (entry p) (fun _ h => h) run

theorem result (p : Plan) {v : Nat} (run : Reachable (model p) (boot p) (.exit v)) :
    v = p.fallback ∨ v = p.value := by
  have ok : inputResult (program p) 0 .idle v := execution p run
  obtain ⟨_,post⟩ := ok
  exact post

end Makoto.S1.TaskProgram
