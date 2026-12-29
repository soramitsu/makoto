import HostCellProjection

/-! Ordinary execution in the parent between shared operations. Check both
    disjoint roots after every step and retain the original heap cursor,
    stock and rights frame. The proof transports the observed execution to
    any allocation oracle, including the one used to construct the cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def fixed := EchoShared.install prior cells.mu cells.atom

def vacant (m : Memory) : Bool :=
  m.host.calls.live.store.locals[12]? == some Raw.Full.empty &&
    m.host.calls.live.store.locals[17]? == some Raw.Full.empty

variable {p : Schema.Program} {f : Func} {q t : Start} {xs : List Nat}
  {o : Heap.Oracle} {i : Nat} {m : Memory}

theorem separate (frame : q.aux = fixed) (clear : vacant q.data = true) : Separate q := by
  simp only [vacant,Bool.and_eq_true,beq_iff_eq] at clear
  intro j atSlot
  by_cases a : j = 12
  · subst j; exact clear.1
  by_cases b : j = 17
  · subst j; exact clear.2
  simp [frame,fixed,EchoShared.install,setSlot,a,b,prior] at atSlot

def runPathAt (b : Raw.Budget) (p : Schema.Program) (f : Func) : List Nat → Start → Option Start
  | [],q => some q
  | i::xs,q => do
    guard (place Raw.machine q.ctrl.live.stack == i && independent p q.ctrl.live.stack &&
      !spent Raw.machine b q.ctrl)
    let .ok d := effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack | none
    let event := Raw.step Raw.machine p b d.advice q.ctrl
    guard ((generic grant).shape p f d.data && event.status == .running && d.result.isNone)
    guard (vacant d.data && d.data.next == q.data.next && d.data.stock == q.data.stock)
    runPathAt b p f xs ⟨event.state,d.data,q.aux⟩

abbrev runPath := runPathAt root.budget

inductive RouteAt (b : Raw.Budget) (p : Schema.Program) (f : Func) (o : Heap.Oracle) : List Nat → Start → Start → Prop where
  | endAt (q : Start) (free : Separate q) : RouteAt b p f o [] q q
  | step {i : Nat} {xs : List Nat} {q t : Start} {d : Raw.Full.Reply Memory Raw.Full.Value}
      (position : place Raw.machine q.ctrl.live.stack = i) (free : Separate q)
      (room : spent Raw.machine b q.ctrl = false)
      (move : Go Raw.machine (generic o) p f b q.ctrl q.data d)
      (cursor : d.data.next = q.data.next) (stock : d.data.stock = q.data.stock)
      (tail : RouteAt b p f o xs ⟨(Raw.step Raw.machine p b d.advice q.ctrl).state,d.data,q.aux⟩ t) :
      RouteAt b p f o (i::xs) q t

abbrev Route := RouteAt root.budget

variable {b : Raw.Budget}

private theorem atOrdinary {k : Raw.Spine Raw.Window} (ok : independent p k = true) (o : Heap.Oracle) :
    effectAt Raw.machine (generic o) p f m k =
      effectAt Raw.machine (generic grant) p f m k := by
  cases k with
  | nil => rfl
  | cons a tail =>
    cases a with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      simp only [independent,effectAt] at ok ⊢
      cases eq : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,rest⟩ := pair
        rw [eq] at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
        simp only [generic,HostReserve.engine,HostReserve.perform,ok.1,Bool.false_eq_true,
          ite_false,HostBox.perform,ok.2]

theorem tracedAt (frame : q.aux = fixed) (free : Separate q)
    (ran : runPathAt b p f xs q = some t) (o : Heap.Oracle) : RouteAt b p f o xs q t := by
  induction xs generalizing q with
  | nil =>
    simp only [runPathAt,Option.some.injEq] at ran
    subst t; exact .endAt q free
  | cons i xs ih =>
    rw [runPathAt] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ran
    obtain ⟨_,⟨⟨position,plain⟩,room⟩,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.isNone_iff_eq_none] at ran
    obtain ⟨_,⟨⟨shape,go⟩,no⟩,_,⟨⟨clear,cursor⟩,stock⟩,next⟩ := ran
    have same := atOrdinary (m := q.data) (f := f) plain o
    exact .step position free room ⟨same.trans did,shape,go,no⟩ cursor stock
      (ih frame (separate frame clear) next)

theorem traced (frame : q.aux = fixed) (free : Separate q)
    (ran : runPath p f xs q = some t) (o : Heap.Oracle) : Route p f o xs q t :=
  tracedAt frame free ran o

theorem RouteAt.result (h : RouteAt b p f o xs q t) :
    Live Raw.machine (generic o) p f b xs.length q.ctrl q.data t.ctrl t.data ∧
    Separate t ∧ t.aux = q.aux ∧ t.data.next = q.data.next ∧ t.data.stock = q.data.stock := by
  induction h with
  | endAt _ free => exact ⟨.here _ _,free,rfl,rfl,rfl⟩
  | step _ _ _ move cursor stock _ ih =>
    obtain ⟨live,free,slots,last,kept⟩ := ih
    exact ⟨.more move live,free,slots,last.trans cursor,kept.trans stock⟩

#print axioms tracedAt
#print axioms traced
#print axioms RouteAt.result
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
