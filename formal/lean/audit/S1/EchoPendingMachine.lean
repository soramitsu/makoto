import EchoPendingHistory

/-! Projection of the accept, spawn, completion and shutdown control
    states of Echo. Host calls may return any signed descriptor or
    wakeup. Service work precedes the worker's increment. Multiple
    workers may complete before the parent runs again. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def ceiling : Nat := 18446744073709551615

def increment (n : Nat) := if n < ceiling then n+1 else n

def closing (limit n : Nat) : Bool := decide (limit ≠ 0 ∧ limit ≤ n)

def scratch (n : Nat) : Store :=
  { locals := (List.replicate 50 empty).set 22 (word n) }

def checkLoad (g : Func) (n : Nat) (value : V) : Bool :=
  match value with
  | .node (.number x .U64) [] =>
    match decision g (scratch n) x with
    | .ok result => result
    | .error _ => false
  | _ => false

theorem tested (g : Func) (n : Nat) (x : Int) :
    checkLoad g n (word x) = decide (x ≥ (n : Int)) := by
  have loadOk : writable (scratch n) 46 := ⟨empty,rfl,by simp [empty,Value.owners,Kind.owns]⟩
  have cmpOk : writable (scratch n) 47 := ⟨empty,rfl,by simp [empty,Value.owners,Kind.owns]⟩
  have accepted : (scratch n).locals[22]? = some (word n) := rfl
  simp only [checkLoad,word,number,guardResult g x accepted loadOk cmpOk]

inductive Frame where
  | accept (n : Nat)
  | fork (n : Nat)
  | refused (n : Nat)
  | poll (n : Nat)
  | test (n : Nat) (v : V)
  | park (n : Nat)
  | stop
  | serve
  | notify
  | done

def job : Role Frame where
  legal i q := match q with
    | .serve | .notify | .done => i ≠ mainId
    | _ => i = mainId
  due q := match q with
    | .serve | .refused _ => true
    | _ => false

def accepted (n : Nat) (x : V) : Frame :=
  match x with
  | .node (.number socket .I64) [] => if 0 ≤ socket then .fork (increment n) else .accept n
  | _ => .accept n

def outcome (n : Nat) : Option Nat → Frame
  | none => .refused n
  | some _ => .accept n

abbrev Service := Tasks.Machine Frame V Unit
abbrev ServicePool := Pool Frame V
abbrev ServiceAction := Action Frame V Unit

def dispatch (g : Func) (limit j cell : Nat) : Frame → ServiceAction
  | .accept n => if closing limit n then .next (.poll n)
    else .host (fun _ => True) (accepted n)
  | .fork n => .spawn 14 .serve (outcome n)
  | .refused n => .atomic j cell (op .failed (fun _ _ => .accept n))
  | .poll n => .atomic j cell (op .poll (fun _ x => .test n x))
  | .test n v => .next (if checkLoad g n v then .stop else .park n)
  | .park n => .host (fun _ => True) (fun _ => .poll n)
  | .stop => .ret (number 0 .U8)
  | .serve => .atomic j cell (op .service (fun _ _ => .notify))
  | .notify => .host (fun _ => True) (fun _ => .done)
  | .done => .ret unit

def service (g : Func) (limit j cell : Nat) : Service :=
  ⟨dispatch g limit j cell,fun _ => AtomicWords.add⟩

def beginPool (j cell : Nat) : ServicePool :=
  ⟨Table.empty.push (.live 10 (.accept 0)),
    ⟨j+1,fun l => if l = j then some ⟨.atomic,cell,word 0⟩ else none⟩⟩

theorem choose (n : Nat) (x : V) : accepted n x = .accept n ∨ accepted n x = .fork (increment n) := by
  unfold accepted
  split
  · split <;> simp
  · simp

variable {f : Site → Stmt} {j : Nat}

theorem callsAt {a : Site} (read : ∀ a, recognize (f a) = some a) (pos : 0 < j)
    (mu : Handle) (cell : Nat) (k : K Frame) :
    request (F := Unit) (refs a mu (counter j cell)) cell (f a) k =
      some (.atomic j cell (op a k)) := by
  simp [request,identified (read a) mu cell pos]

theorem obeys (g : Func) (limit cell : Nat) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a) :
    Follows (service g limit j cell) job j cell f := by
  intro i q ok
  cases q with
  | accept n =>
    apply Local.other
    simp only [service,dispatch]
    split
    · exact ⟨ok,rfl⟩
    · intro x _
      rcases choose n x with e | e <;> rw [e] <;> exact ⟨ok,rfl⟩
  | fork n =>
    exact .launch (t := 14) (child := .serve) (k := outcome n) ok rfl rfl
      (fun _ lt => ⟨Nat.ne_of_gt lt,rfl,ok,rfl⟩) ok rfl
  | refused n =>
    exact .visit .failed (mutexHandle 1) (fun _ _ => .accept n) ok rfl
      (callsAt read pos _ _ _) (fun _ => ⟨ok,rfl⟩)
  | poll n =>
    exact .visit .poll (mutexHandle 1) (fun _ x => .test n x) ok rfl
      (callsAt read pos _ _ _) (fun _ => ⟨ok,rfl⟩)
  | test n v =>
    apply Local.other
    simp only [service,dispatch]
    split <;> exact ⟨ok,rfl⟩
  | serve =>
    exact .visit .service (mutexHandle 1) (fun _ _ => .notify) ok rfl
      (callsAt read pos _ _ _) (fun _ => ⟨ok,rfl⟩)
  | park | notify => exact .other (fun _ _ => ⟨ok,rfl⟩)
  | stop | done => exact .other rfl

theorem record (g : Func) (limit cell : Nat) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a) {u : ServicePool}
    (run : Reachable (service g limit j cell) (.running (beginPool j cell)) (.running u)) :
    ∃ n w xs, Account (service g limit j cell) (beginPool j cell) j cell f n w xs u ∧
      Tracked job u.tasks w ∧ w.length + count xs = n ∧
      u.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧ (count xs = n ↔ settled job u.tasks) :=
  observed rfl pos read (by simp [beginPool]) (Nat.lt_succ_self _) (obeys g limit cell pos read)
    (Tracked.initial rfl rfl) run

#print axioms tested
#print axioms record
end Makoto.S1.EchoCounter
