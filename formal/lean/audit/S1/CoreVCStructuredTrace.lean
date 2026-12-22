import CoreVCStructuredEntry

/-! Observe every outgoing call by main, including calls under a branch
or made on successive iterations. The optional monitor is the runner
provided to the interpreter. Recording a call never checks a contract. -/
namespace Makoto.S1.CoreVC.Native.Structured
open Bridge
open Calls (Runner Extends)
open Calls.Mixed (dispatch direct)
open Entry (Event)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev LogBlock := List Schema.Stmt → State → Option (State × List Event)

def repeatLoop (nested : LogBlock) (w : Loop.Cycle) :
    Nat → State → Option (State × List Event)
  | 0,_ => none
  | k+1,s => do
    let (t,head) ← nested w.head s
    let x ← eval t none w.test
    if x = 0 then pure (t,head) else
      guard (x = 1)
      let (u,body) ← nested w.body t
      let (v,rest) ← repeatLoop nested w k u
      return (v,head ++ (body ++ rest))

def recordOp (run : Runner) (f : Schema.Func) (d : Nat) (nested : LogBlock) :
    Calls.Mixed.Op → State → Option (State × List Event)
  | .cycle w,s => repeatLoop nested w d s
  | .basic (.inr c),s => do
    let vs ← Calls.readArgs f s c.args
    let (t,x) ← run c.target vs
    let k ← slot f c.dst
    guard (k.fits x)
    return (Bridge.set s c.dst x,[⟨c.target,vs,t,x⟩])
  | .basic (.inl (.branch test yes no)),s => do
    let bit ← eval s none test
    guard (bit = 0 ∨ bit = 1)
    nested (if bit = 1 then yes else no) s
  | .basic (.inl op),s => do
    return (← perform (fun _ _ => none) op s,[])

def record (run : Runner) (f : Schema.Func) (d : Nat) : Nat → LogBlock
  | 0,_,_ => none
  | _+1,[],s => some (s,[])
  | n+1,a :: rest,s => do
    let op ← Calls.Mixed.decode f a
    let (t,first) ← recordOp run f d (record run f d n) op s
    let (u,more) ← record run f d n rest t
    return (u,first ++ more)

variable {f : Schema.Func} {old new : Runner} {d e n m : Nat} {s t : State} {es : List Event}

private theorem repeat_extends {a b : LogBlock} {w : Loop.Cycle}
    (ih : ∀ {code s r}, a code s = some r → b code s = some r)
    (ticks : d ≤ e) (ok : repeatLoop a w d s = some (t,es)) :
    repeatLoop b w e s = some (t,es) := by
  induction d generalizing e s es with
  | zero => contradiction
  | succ d step =>
    cases e with
    | zero => omega
    | succ e =>
      rw [repeatLoop] at ok ⊢
      obtain ⟨⟨u,head⟩,seen,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x,test,ok⟩ := Option.bind_eq_some_iff.mp ok
      refine Option.bind_eq_some_iff.mpr ⟨_,ih seen,Option.bind_eq_some_iff.mpr ⟨x,test,?_⟩⟩
      by_cases zero : x = 0
      · simp [zero] at ok ⊢
        exact ok
      · simp only [zero,if_false] at ok ⊢
        obtain ⟨_,one,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨v,body⟩,bodyRun,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨z,rest⟩,later,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        exact Option.bind_eq_some_iff.mpr ⟨_,one,Option.bind_eq_some_iff.mpr ⟨_,ih bodyRun,
          Option.bind_eq_some_iff.mpr ⟨_,step (Nat.le_of_succ_le_succ ticks) later,rfl⟩⟩⟩

private theorem op_extends {a b : LogBlock} {op : Calls.Mixed.Op} {out : State × List Event}
    (sup : Extends old new) (ih : ∀ {code s r}, a code s = some r → b code s = some r)
    (ticks : d ≤ e) (ok : recordOp old f d a op s = some out) :
    recordOp new f e b op s = some out := by
  cases op with
  | cycle w =>
    cases out
    exact repeat_extends ih ticks ok
  | basic basic =>
    cases basic with
    | inr c =>
      rw [recordOp] at ok ⊢
      obtain ⟨vs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨reply,call,ok⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.bind_eq_some_iff.mpr ⟨vs,read,Option.bind_eq_some_iff.mpr ⟨reply,sup call,ok⟩⟩
    | inl a =>
      cases a with
      | write | check => exact ok
      | branch test yes no =>
        rw [recordOp] at ok ⊢
        obtain ⟨x,read,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
        exact Option.bind_eq_some_iff.mpr ⟨x,read,Option.bind_eq_some_iff.mpr ⟨_,guarded,ih ok⟩⟩

theorem record_extends {raw : List Schema.Stmt} {out : State × List Event}
    (sup : Extends old new) (ticks : d ≤ e) (budget : n ≤ m)
    (ok : record old f d n raw s = some out) : record new f e m raw s = some out := by
  induction n generalizing raw s out m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le := Nat.le_of_succ_le_succ budget
      cases raw with
      | nil => exact ok
      | cons stmt raw =>
        rw [record] at ok ⊢
        obtain ⟨op,read,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨u,left⟩,first,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨reply,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
        exact Option.bind_eq_some_iff.mpr ⟨op,read,
          Option.bind_eq_some_iff.mpr ⟨_,op_extends sup (fun h => ih le h) ticks first,
          Option.bind_eq_some_iff.mpr ⟨reply,ih le rest,ok⟩⟩⟩

def Trace (p : Schema.Program) (f : Schema.Func) (raw : List Schema.Stmt)
    (t : State) (es : List Event) : Prop :=
  ∃ m d, record (dispatch p m d) f d m raw.dropLast (initial []) = some (t,es) ∨
         record (direct p m d) f d m raw.dropLast (initial []) = some (t,es)

variable {p : Schema.Program} {raw : List Schema.Stmt}

private theorem direct_trace (ran : Trace p f raw t es) :
    ∃ m d, record (direct p m d) f d m raw.dropLast (initial []) = some (t,es) := by
  obtain ⟨m,d,ok⟩ := ran
  exact ⟨m,d,ok.elim (record_extends (Calls.Mixed.stable p (Nat.le_refl m)
    (Nat.le_refl d)).2 (Nat.le_refl _) (Nat.le_refl _)) id⟩

theorem deterministic {u : State} {ys : List Event}
    (first : Trace p f raw t es) (second : Trace p f raw u ys) : t = u ∧ es = ys := by
  obtain ⟨m,d,a⟩ := direct_trace first
  obtain ⟨n,e,b⟩ := direct_trace second
  have l := Nat.le_max_left m n
  have r := Nat.le_max_right m n
  have s := Nat.le_max_left d e
  have t := Nat.le_max_right d e
  have left := record_extends (Calls.Mixed.extends_direct p l s) s l a
  have right := record_extends (Calls.Mixed.extends_direct p r t) t r b
  exact Prod.mk.inj (Option.some.inj (left.symm.trans right))

#print axioms record_extends
#print axioms deterministic
end Makoto.S1.CoreVC.Native.Structured
