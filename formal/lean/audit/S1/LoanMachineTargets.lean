import LoanMachineTotal

/-! A control invariant for the merged scalar loop. Every reached call
uses a particular target, including calls hidden behind a loop head. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Targets
open CoreVC.Native
open CoreVC.Calls.Mixed (decode)
set_option autoImplicit false
set_option maxHeartbeats 5500000

def leaf (j : Nat) : CoreVC.Calls.Mixed.Op → Bool
  | .basic (.inr c) => c.target == j
  | .basic (.inl (.branch ..)) | .cycle _ => false
  | _ => true

def straight (j : Nat) (f : Schema.Func) (xs : List Schema.Stmt) :=
  xs.all (fun s => (decode f s).any (leaf j))

def cycle (j : Nat) (f : Schema.Func) (w : CoreVC.Loop.Cycle) :=
  straight j f w.head && straight j f w.body

def allows (j : Nat) (f : Schema.Func) : CoreVC.Calls.Mixed.Op → Bool
  | .cycle w => cycle j f w
  | op => leaf j op

def admits (j : Nat) (f : Schema.Func) (xs : List Schema.Stmt) :=
  xs.all (fun s => (decode f s).any (allows j f))

def task (j : Nat) : Machine.Task → Bool
  | .block f xs => admits j f xs
  | .instr f op => allows j f op
  | .decideLoop f w => cycle j f w
  | .restore _ site _ _ _ => site.target == j

def calls (j : Nat) : Machine.Label → Prop
  | .silent => True
  | .push i _ => i = j
  | .pop e => e.target = j

def Closed (p : Schema.Program) (j : Nat) :=
  ∀ f b, p.fns[j]? = some f → CoreVC.body f = some b → admits j f b.stmts = true

variable {p : Schema.Program} {j : Nat} {f : Schema.Func} {xs : List Schema.Stmt}
  {c z : Machine.Config} {l : Machine.Label} {m : Nat}

theorem simple (ok : straight j f xs = true) : admits j f xs = true := by
  refine List.all_eq_true.mpr ?_
  intro s mem
  have a := List.all_eq_true.mp ok s mem
  cases h : decode f s with
  | none => simp [h] at a
  | some op =>
    rw [h] at a
    cases op with
    | basic => exact a
    | cycle => contradiction

theorem preserves (all : Closed p j) (ok : c.stack.all (task j) = true)
    (st : Machine.step p c = some (l,z)) :
    calls j l ∧ z.stack.all (task j) = true := by
  obtain ⟨stack,s⟩ := c
  cases stack with
  | nil => contradiction
  | cons top rest =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases top with
    | block f xs =>
      cases xs with
      | nil => cases st; exact ⟨trivial,tail⟩
      | cons a xs =>
        obtain ⟨op,seen,h⟩ := Option.bind_eq_some_iff.mp st
        cases h
        simp only [task,admits,List.all_cons,Bool.and_eq_true,seen,Option.any_some] at first
        exact ⟨trivial,Bool.and_eq_true_iff.mpr ⟨first.1,Bool.and_eq_true_iff.mpr ⟨first.2,tail⟩⟩⟩
    | instr f op =>
      cases op with
      | cycle w =>
        cases st
        have front := simple (Bool.and_eq_true_iff.mp first).1
        exact ⟨trivial,Bool.and_eq_true_iff.mpr ⟨front,Bool.and_eq_true_iff.mpr ⟨first,tail⟩⟩⟩
      | basic a =>
        cases a with
        | inl op =>
          cases op with
          | branch => contradiction
          | write | check =>
            obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp st
            obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
            cases last
            exact ⟨trivial,tail⟩
        | inr call =>
          have target : call.target = j := eq_of_beq first
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp st
          obtain ⟨g,atIndex,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,body,last⟩ := Option.bind_eq_some_iff.mp h
          cases last
          rw [target] at atIndex
          exact ⟨target,Bool.and_eq_true_iff.mpr
            ⟨all _ _ atIndex body,Bool.and_eq_true_iff.mpr ⟨first,tail⟩⟩⟩
    | restore f a old args b =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp st
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
      cases last
      exact ⟨eq_of_beq first,tail⟩
    | decideLoop f w =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp st
      dsimp only at h
      split at h
      · cases h; exact ⟨trivial,tail⟩
      have body := simple (Bool.and_eq_true_iff.mp first).2
      simp only [bind,Option.bind,pure] at h
      repeat' first | contradiction | (cases h; exact ⟨trivial,Bool.and_eq_true_iff.mpr
        ⟨body,Bool.and_eq_true_iff.mpr ⟨first,tail⟩⟩⟩) | dsimp only at h | split at h

theorem invariant (all : Closed p j) (ok : c.stack.all (task j) = true)
    (path : Machine.Prefix p c m z) : z.stack.all (task j) = true := by
  induction path with
  | nil => exact ok
  | snoc _ st ih => exact (preserves all ih st).2

#print axioms preserves
#print axioms invariant
end Makoto.S1.Loans.Nested.Borrow.Joint.Targets
