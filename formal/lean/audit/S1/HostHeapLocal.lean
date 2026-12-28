import HostHeapChoice

/-! A box request consumes a decision even when refused. A reservation
    that fits or exceeds the layout bound does not consume a decision. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

variable {s : State} {o u : Oracle} {rs : Machine.Tape obs}

private theorem sameBox (eq : u s.next = o s.next) (tail : Machine.Tape obs) :
    allocate u p (attach s tail) k = allocate o p (attach s rs) k := by
  simp only [allocate,box,attach,BoxOracle.install,BoxOracle.draw,Heap.run,eq]
  rfl

private theorem advance {t : BoxOracle.State}
    (ok : allocate o p (attach s rs) k = some t) : s.next < t.next := by
  obtain ⟨_,_,_,_,_,put⟩ := allocated ok
  simp only [BoxOracle.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists] at put
  obtain ⟨_,_,_,_,_,draw,_,_,rfl⟩ := put
  cases choice : o s.next <;> cases stock : s.stock <;>
    simp [BoxOracle.draw,Heap.run,box,attach,choice,stock] at draw
  all_goals obtain ⟨_,rfl⟩ := draw; exact Nat.lt_succ_self _

theorem boxes (s : State) (p : Schema.Program) (k : StmtKind) :
    Local s (fun o rs => HostBox.perform o p (attach s rs) k : Action obs) := by
  by_cases tag : HostBox.marked p k = true
  · intro o rs
    simp only [select,HostBox.perform,tag,ite_true]
    rw [sameBox (o := o) (rs := rs) (u := fun _ => o s.next) rfl]
    constructor
    · cases allocate o p (attach s rs) k <;> rfl
    · intro u tail eq
      refine ⟨tail,?_⟩
      have bit : u s.next = o s.next := by
        apply eq
        cases h : allocate o p (attach s rs) k with
        | none => exact Nat.lt_succ_self _
        | some t => exact advance h
      rw [sameBox (rs := rs) bit]
      cases allocate o p (attach s rs) k <;> rfl
  · simp only [HostBox.perform,if_neg tag]
    exact host s p k

private theorem choice {a : Site} {x y : Bool}
    (eq : (choose a x).asked = true → y = x) : choose a y = choose a x := by
  by_cases fits : a.vector.elems.length + a.n ≤ a.vector.cap
  · simp [choose,fits]
  by_cases room : a.vector.elems.length + a.n ≤ Heap.limit a.width
  · rw [eq (by cases x <;> simp [choose,fits,room])]
  · simp [choose,fits,room]

theorem request (s : State) (p : Schema.Program) (k : StmtKind) :
    Local s (fun o rs => HostReserve.perform o p (attach s rs) k : Action obs) := by
  by_cases tag : HostReserve.marked p k = true
  · intro o rs
    simp only [select,HostReserve.perform,tag,ite_true,attach]
    cases ready : prepare p s.calls k with
    | none => exact ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
    | some a =>
      cases stock : s.stock with
      | nil => exact ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
      | cons id ids =>
        refine ⟨rfl,fun u tail eq => ⟨tail,?_⟩⟩
        have same : choose a (u s.next) = choose a (o s.next) := by
          apply choice
          intro asked
          apply eq
          change s.next < s.next + (choose a (o s.next)).asked.toNat
          simp [asked]
        simp only [HostReserve.apply,same]
        rfl
  · simp only [HostReserve.perform,if_neg tag]
    exact boxes s p k

def operation (cur : Raw.Cursor C) (p : Schema.Program) (f : Func)
    (s : State) (stack : Raw.Spine C) : Action obs :=
  fun o rs => effectAt cur (engine obs o) p f (attach s rs) stack

theorem localStep (s : State) (stack : Raw.Spine C) :
    Local s (operation (obs := obs) cur p f s stack) := by
  match stack with
  | [] => exact fun _ _ => ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
  | .block x :: _ =>
    unfold operation
    simp only [effectAt]
    cases cur.fetch x with
    | none => exact fun _ _ => ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
    | some pair => exact request s p pair.1.kind
  | .loop l .head _ :: _ => exact ordinary s (Calls.branch s.calls l.cond)
  | .loop _ .top _ :: _ => exact fun _ _ => ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩
  | .loop _ .body _ :: _ => exact fun _ _ => ⟨rfl,fun _ tail _ => ⟨tail,rfl⟩⟩

#print axioms localStep
end Makoto.S1.HostReserve.VC
