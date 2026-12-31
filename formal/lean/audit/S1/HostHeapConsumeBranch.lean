import HostHeapConsumeArm

/-! The engine observes the actual pending option, including its
    slot. A denial runs the empty arm and preserves all earlier debt.
    A grant installs one active handle at the specified binder. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def used (f : Func) (s : State) (c : Option Cell) : State :=
  ended f (Export.owners c ++ s.data.store.retired) s.data.next s.data.stock

def taken (f : Func) (r : Caller) (s : State) : Option Cell → State
  | none => used f s none
  | some cell => handles f cell s.data.next s.data.stock s.data.store.retired [r.root]

def choice (r : Caller) (grant : Bool) := if grant then r.arm else []

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job} {o : Heap.Oracle}
    {s : State} {z : Window} {fid tick site : Nat} {loc : Span} {c : Option Cell}

theorem branch (sel : Checked p a f j) :
    let t := installed f j.caller.dst s c
    let v := taken f j.caller s c
    SharedHeap.choose f a t j.caller.branch = some (v,choice j.caller c.isSome) ∧
      perform a o p f (home t) j.caller.branch =
        .ok {data := home v, advice := {arm := if c.isSome then 0 else 1}} := by
  have picked : SharedHeap.choose f a (installed f j.caller.dst s c) j.caller.branch =
      some (taken f j.caller s c,choice j.caller c.isSome) := by
    cases c <;>
      simp [SharedHeap.choose,installed,Caller.branch,sel.opt,sel.shared,SharedHeap.pick,
        Entry.roots,guard,expose,SharedHeap.free,State.roots,blank,(Export.atLocal sel.shared).1,
        sel.apart,Value.kind,Value.children,handles,drop,remove,retire,SharedHeap.rest,
        Entry.ids,choice,taken,used,ended,Export.owners]
  refine ⟨picked,?_⟩
  change outside a o p f (installed f j.caller.dst s c) j.caller.branch = _
  have planOk : plan p {} ⟨j.caller.branch,0,⟨0,0,0⟩⟩ = .enter j.caller.arm := rfl
  rw [outside,planOk,picked]
  rfl

theorem resume (sel : Checked p a f j)
    (fit : (c.all fun cell => cell.value.live && fits p false 64 a.ty cell.value) = true)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (safe : Good (taken f j.caller s c)) :
    Run p f a o (pc fid (machine.start (choice j.caller c.isSome)) [.block z] [] tick)
      (home (taken f j.caller s c)) (tick+(choice j.caller c.isSome).length+1)
      ((choice j.caller c.isSome).length+2) (ends (used f s c)) := by
  cases c with
  | none =>
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop (machine.init []) safe rfl (Nat.le_succ _) (leave found tail sel.ret safe rfl rfl)
  | some cell =>
    have fit' := (Bool.and_eq_true_iff.mp fit).2
    exact arm (cell := cell) (machine.init j.caller.arm) tail sel.ret fit' sel.use safe

#print axioms branch
#print axioms resume
end Makoto.S1.HostReserve.Shared.Consume
