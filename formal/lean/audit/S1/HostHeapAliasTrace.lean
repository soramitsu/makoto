import HostHeapAliasCut

/-! A receipt for every call in a successful arm. Each clone is
    observed through the destination root and the same cell, together
    with the published declaration and its continuation obligation. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def Receipt (p : Schema.Program) (a : Interface) (i : Nat) (o : Heap.Oracle)
    (n : Nat) (op : Heap.Call Full.Value) (answer : Heap.Reply Full.Value) (next : Nat) : Prop :=
  Heap.run o n op = some (answer,next) ∧
  ∃ raw decl, p.fns[i]? = some raw ∧
    Heap.Contracts.record a.ty a.spelling (Heap.Contracts.tag op) = some decl ∧
    raw.json = decl.json ∧ Heap.Contracts.Ensures decl op answer ∧
    next = n + Heap.draws op ∧
    ∀ Q, Heap.Contracts.Obligation decl op Q → Q answer

def Clone (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (k : StmtKind)
    (before after : State) (cell : Cell) : Prop :=
  ∀ dest target args ghosts, k = .Call dest target args ghosts →
    ∃ src dst i, dest = some dst ∧ target = .Fn i ∧ args = [.Shared ⟨src,[]⟩] ∧ ghosts = [] ∧
      src ∈ before.roots ∧ dst ∉ before.roots ∧ after.cells = [.active dst before.roots cell] ∧
      after.data = before.data ∧
      Receipt p a i o before.data.next (.sharedClone cell.value) (.cloned cell.value) after.data.next

def Steps (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (cell : Cell) (n : Nat) (ids : List Nat) : List Nat → Block → List State → Prop
  | slots,[],cuts => slots = [] ∧ cuts = []
  | slots,stmt::rest,cuts =>
    ∃ more tail, nextSlots p f a slots stmt.kind = some more ∧
      cuts = handles f cell n ids more::tail ∧
      Clone p a o stmt.kind (handles f cell n ids slots) (handles f cell n ids more) cell ∧
      Steps p f a o cell n ids more rest tail

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {b : Budget} {fuel fid tick n : Nat} {slots more ids : List Nat} {cell : Cell}
    {op : StmtKind} {code : Block} {w z : Window} {out : Answer Window State Full.Value}

theorem recorded (ok : nextSlots p f a slots op = some more) :
    Clone p a o op (handles f cell n ids slots) (handles f cell n ids more) cell := by
  unfold nextSlots at ok
  split at ok <;> try contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Bool.and_eq_true,Option.some.injEq] at ok
    obtain ⟨_,_,_,⟨_,linked⟩,_,⟨on,off,_⟩,_,_,rfl⟩ := ok
    intro dest target args ghosts isCall
    cases isCall
    refine ⟨_,_,_,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
    · rw [view.1]; exact on
    · rw [view.1]; exact off
    · rw [view.1];rfl
    · cases slots <;> first | rfl | contradiction
    · rw [view.2.2.1,view.2.2.1]
      exact ⟨rfl,SharedHeap.contract (op := .sharedClone cell.value) (oracle := o) linked trivial rfl⟩
  all_goals intro dest target args ghosts isCall; contradiction

theorem observedArm (pos : machine.rest w = code)
    (fit : fits p false 64 a.ty cell.value = true) (ok : scan p f a slots code = true)
    (ran : drive machine (engine a o) p f b fuel (point fid w [.block z] tick)
      (handles f cell n ids slots) = .success out) :
    ∃ cuts after, out.history = cuts ++ after ∧ cuts.length = code.length ∧
      Steps p f a o cell n ids slots code cuts := by
  induction code generalizing w slots tick fuel out with
  | nil => exact ⟨[],out.history,rfl,rfl,by simpa only [scan,List.isEmpty_iff] using ok,rfl⟩
  | cons stmt rest ih =>
    obtain ⟨op,site,sp⟩ := stmt
    simp only [scan,Option.any_eq_true] at ok
    obtain ⟨more,checked,ok⟩ := ok
    obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
    obtain ⟨eff,plain,_,noBranch,noReturn,_⟩ :=
      progress (n := n) (ids := ids) checked fit o site sp
    obtain ⟨m,later,nextRun,cut⟩ := peelNext found eff plain noBranch noReturn ran
    obtain ⟨cuts,tail,hist,len,proof⟩ := ih after ok nextRun
    rw [cut,hist]
    exact ⟨_::cuts,tail,rfl,congrArg Nat.succ len,more,cuts,checked,rfl,recorded checked,proof⟩

#print axioms recorded
#print axioms observedArm
end Makoto.S1.HostReserve.Shared.Alias
