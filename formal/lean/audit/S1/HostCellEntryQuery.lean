import HostCellEntryExact

/-! An ordinary prefix before allocation sees only the host answers
    at the requests it actually issued. Preserve the remaining tape,
    the allocator cursor and the entire supply of identities. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

abbrev Log := List (HostLive.Site × Host.Reply)

def ask (p : Schema.Program) (s : HostBox.Memory obs) : Raw.Spine Raw.Window → Option HostLive.Site
  | .block w :: _ => do
    let (stmt,_) ← Raw.machine.fetch w
    if Machine.marked p stmt.kind then
      return (← Machine.check p s.host.calls stmt.kind).2
    else none
  | _ => none

def record (s : HostBox.Memory obs) : Option HostLive.Site → Log
  | none => []
  | some a => [(a,(s.host.tape 0 a).val)]

def agrees (rs : Machine.Tape obs) : Log → Prop
  | [] => True
  | (a,r)::xs => (rs 0 a).val = r ∧ agrees (Machine.tail rs) xs

def unused (rs : Machine.Tape obs) : Log → Machine.Tape obs
  | [] => rs
  | _::xs => unused (Machine.tail rs) xs

theorem pieces {xs ys : Log} (ok : agrees rs (xs ++ ys)) :
    agrees rs xs ∧ agrees (unused rs xs) ys ∧ unused rs (xs ++ ys) = unused (unused rs xs) ys := by
  induction xs generalizing rs with
  | nil => exact ⟨trivial,ok,rfl⟩
  | cons head xs ih =>
    obtain ⟨a,r⟩ := head
    simp only [List.cons_append,agrees,unused] at ok ⊢
    obtain ⟨left,right,eq⟩ := ih ok.2
    exact ⟨⟨ok.1,left⟩,right,eq⟩

def replace (s : HostBox.Memory obs) (rs : Machine.Tape obs) (i : Nat) (stock : List Nat) :
    HostBox.Memory obs := ⟨{s.host with tape := rs},i,stock⟩

def output (rs : Machine.Tape obs) (i : Nat) (stock : List Nat) :
    X (HostBox.Change obs) → X (HostBox.Change obs)
  | .error e => .error e
  | .ok d => .ok {d with data := replace d.data rs i stock}

theorem effect (plain : Mutex.independent p stack = true)
    (same : agrees rs (record s (ask p s stack))) (i : Nat) (stock : List Nat)
    (o u : Heap.Oracle) :
    effectAt Raw.machine (engine obs u) p f (replace s rs i stock) stack =
    output (unused rs (record s (ask p s stack))) i stock
      (effectAt Raw.machine (engine obs o) p f s stack) := by
  cases stack with
  | nil => rfl
  | cons fr tail =>
    cases fr with
    | loop l ph first =>
      cases ph <;> try rfl
      simp only [effectAt,engine,HostReserve.engine,HostBox.engine,Machine.engine,replace]
      cases Calls.branch s.host.calls l.cond <;> rfl
    | block w =>
      simp only [Mutex.independent,ask,effectAt] at plain same ⊢
      cases got : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,rest⟩ := pair
        rw [got] at plain same
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at plain
        simp only [engine,HostReserve.engine,HostReserve.perform,plain.1,Bool.false_eq_true,
          ite_false,HostBox.perform,plain.2,Machine.perform,replace]
        cases tagged : Machine.marked p stmt.kind with
        | false =>
          simp only [tagged,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,ite_false] at same ⊢
          cases Calls.perform p s.host.calls stmt.kind <;> rfl
        | true =>
          simp only [tagged,Option.bind_eq_bind,Option.bind_some,ite_true] at same ⊢
          cases found : Machine.check p s.host.calls stmt.kind with
          | none => rfl
          | some pair =>
            obtain ⟨g,site⟩ := pair
            simp only [found,Option.bind_some,Option.pure_def,record,agrees] at same
            simp only [same.1]
            cases HostLive.step p g stmt.kind obs s.host.calls.live.store s.host.world
              (s.host.tape 0 site).val with
            | none => rfl
            | some v => obtain ⟨t,w⟩ := v; rfl

#print axioms effect

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
