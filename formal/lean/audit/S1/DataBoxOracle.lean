import DataCallStep

/-! One-frame execution of Core Heap.BoxTryNew. A stock of distinct fresh
    names is an accounting device. The oracle alone chooses whether to
    allocate, and refusal consumes a draw but no name. -/
namespace Makoto.S1.Raw.Full.BoxOracle
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure State where
  store : Store
  next : Nat
  stock : List Nat

abbrev Change := Reply State Value
abbrev Oracle := Heap.Oracle

/-- A typed, bodyless allocation primitive. Check the intrinsic and its data
    interface. Validation of the generated intrinsic contract stays with the
    Core validator. -/
def inputType (p : Program) (f : Func) (i : Nat) : Option Ty := do
  let g ← p.fns[i]?
  let [q] := g.params | none
  let [d] := g.locals | none
  guard (Calls.opOf g = some .BoxTryNew ∧ g.name.modName = "@builtin" ∧ g.isPublic = true ∧
    q.localId = 0 ∧ q.mode = .Value ∧ d.ghost = false ∧ d.isMutable = false ∧ g.requires = [] ∧
    g.ret = .Option (.Box d.ty) ∧ g.effects = [.Alloc] ∧ Effect.Alloc ∈ f.effects ∧
    Calls.declared p g = true ∧ Static.linear p 64 d.ty = false)
  return d.ty

def select : StmtKind → Option (Nat × Nat × Operand)
  | .Call (some l) (.Fn i) [.Value o] [] => some (l,i,o)
  | _ => none

/-- On success the new Box owns the old payload. On failure the payload
    is dropped, including every nested owner. -/
def draw (oracle : Oracle) (n : Nat) (stock : List Nat) (x : Value) (t : Store) : Option (Value × State) :=
  match Heap.run oracle n (.boxTryNew x),stock with
  | some (.allocated (some y),k),a::as => some (.node .some [.node (.box a) [y]],⟨t,k,as⟩)
  | some (.allocated none,k),_ => some (.node .none [],⟨{t with retired := x.owners ++ t.retired},k,stock⟩)
  | _,_ => none

def install (oracle : Oracle) (s : State) (l : Nat) (o : Operand) : Option State := do
  let (x,t) ← readOperand s.store o
  let (v,r) ← draw oracle s.next s.stock x t
  let u ← Calls.result [] r.store v (some l)
  return {r with store := u}

def lift (s : State) (d : Full.Change) : Change := ⟨{s with store := d.data},d.advice,d.result⟩

def liftX (s : State) : X Full.Change → X Change
  | .ok d => .ok (lift s d)
  | .error e => .error e

def perform (oracle : Oracle) (p : Program) (f : Func) (s : State) (k : StmtKind) : X Change :=
  match select k with
  | some (l,i,o) => do
    require (inputType p f i).isSome
    return {data := ← must (install oracle s l o)}
  | none => liftX s (Full.perform f s.store k)

def engine (oracle : Oracle) : Engine State Value Fault where
  perform := perform oracle
  branch s c := liftX s (Full.branch s.store c)
  shape p f s := typed p f s.store
  finish p f s := Full.finish p f s.store
  owned s := s.store.ids ++ s.stock
  gone s := s.store.retired
  held := Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

variable {oracle : Oracle} {s u : State} {p : Program} {f : Func} {i l : Nat} {o : Operand}
variable {k : StmtKind} {d : Change}

/-- The same value-and-draw transition as Chapter 03's heap operation. -/
theorem drawn (x : Value) (oracle : Oracle) (n : Nat) (t : Store) (a : Nat) (as : List Nat) :
    let y := if oracle n then some x else none
    Heap.run oracle n (.boxTryNew x) = some (.allocated y,n+1) ∧
    Heap.Post (.boxTryNew x) (.allocated y) ∧
    draw oracle n (a::as) x t = some (if oracle n then
      (.node .some [.node (.box a) [x]],⟨t,n+1,as⟩)
      else (.node .none [],⟨{t with retired := x.owners ++ t.retired},n+1,a::as⟩)) := by
  cases h : oracle n <;> simp [draw,Heap.run,h,Heap.Post,Heap.Reply.Wf]

theorem delivered {t w : Store} {v : Value} :
    Calls.result [] t v (some l) = some w ↔ assign t ⟨l,[]⟩ v = some w := by
  simp [Calls.result,guard]

theorem listed (picked : select k = some (l,i,o)) : k = .Call (some l) (.Fn i) [.Value o] [] := by
  unfold select at picked
  split at picked <;> try contradiction
  simp only [Option.some.injEq,Prod.mk.injEq] at picked
  obtain ⟨rfl,rfl,rfl⟩ := picked
  rfl

theorem books (oracle : Oracle) (s : State) : (engine oracle).books s = s.store.inventory ++ s.stock := by
  simp [Engine.books,engine,Store.inventory]

/-- A successful primitive effect, including a refused allocation, accounts
    for the old inventory and the remaining names exactly. -/
theorem installed (ok : install oracle s l o = some u) :
    Kept (engine oracle) s {data := u} := by
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,delivered] at ok
  obtain ⟨x,t,read,v,r,took,w,put,rfl⟩ := ok
  have readCount := fun a => operandCount a read
  have putCount := fun a => assignCount a put
  constructor
  · intro a
    simp only [books,List.count_append,emitted,List.count_nil,Nat.add_zero]
    have sum := (readCount a).1
    have added := (putCount a).1
    cases choice : oracle s.next
    · simp only [draw,Heap.run,choice,Bool.false_eq_true,if_false,Option.some.injEq,Prod.mk.injEq] at took
      obtain ⟨rfl,rfl⟩ := took
      simp [Value.owners,Kind.owns,Store.inventory,Store.ids] at added sum ⊢
      omega
    · cases stock : s.stock with
      | nil => simp [draw,Heap.run,choice,stock] at took
      | cons b bs =>
        simp only [draw,Heap.run,choice,stock,if_true,Option.some.injEq,Prod.mk.injEq] at took
        obtain ⟨rfl,rfl⟩ := took
        simp [Value.owners,Kind.owns,List.count_cons] at added ⊢
        omega
  · change s.store.retired <:+ w.retired
    rw [(putCount 0).2,← (readCount 0).2]
    cases choice : oracle s.next <;> cases stock : s.stock <;>
      simp [draw,Heap.run,choice,stock] at took
    all_goals obtain ⟨_,rfl⟩ := took; simp

theorem lifted {d : Full.Change} (oracle : Oracle) (ok : Kept Full.engine s.store d) :
    Kept (engine oracle) s (lift s d) := by
  refine ⟨fun a => ?_,ok.2⟩
  have prior : d.data.inventory.count a + (emitted Full.engine d.result).count a = s.store.inventory.count a := ok.1 a
  have same : emitted (engine oracle) d.result = emitted Full.engine d.result := by
    cases d.result <;> rfl
  simp only [same,books,List.count_append,lift]
  omega

theorem performs (ok : perform oracle p f s k = .ok d) :
    Kept (engine oracle) s d ∧ Listed d k := by
  unfold perform at ok
  split at ok
  · rename_i l i o picked
    simp only [bindOk,reqOk,mustOk,pureOk] at ok
    obtain ⟨_,_,u,put,rfl⟩ := ok
    rw [listed picked]
    exact ⟨installed put,_,rfl⟩
  · cases e : Full.perform f s.store k with
    | error err => rw [e] at ok; contradiction
    | ok a =>
      rw [e] at ok
      cases ok
      obtain ⟨kept,kind⟩ := performKept e
      refine ⟨lifted oracle kept,?_⟩
      cases k <;> exact kind

theorem lawful (oracle : Oracle) : Lawful (engine oracle) where
  keeps _ _ _ _ _ ok := (performs ok).1
  lists _ _ _ _ _ ok := (performs ok).2
  tests s c d ok := by
    change liftX s (Full.branch s.store c) = .ok d at ok
    cases e : Full.branch s.store c with
    | error err => rw [e] at ok; contradiction
    | ok a =>
      rw [e] at ok
      cases ok
      exact ⟨lifted oracle (branchKept e).1,(branchKept e).2⟩

#print axioms drawn
#print axioms lawful
end Makoto.S1.Raw.Full.BoxOracle
