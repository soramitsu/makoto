import HostHeapExportDrop

/-! The value returned by the engine is an option of real Shared cells.
    The outer result option in Reply distinguishes an ordinary step from
    a refusal returned to the caller. Exported owners are charged to the
    result and no longer occur in the store or the fresh supply. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def owners : Option Cell → List Nat
  | none => []
  | some c => c.ids

def released (s : State) : State := {s with cells := []}

def perform (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func) (s : State)
    (k : StmtKind) : Except Full.Fault (Reply State (Option Cell)) :=
  match k with
  | .Return (some (.Move d)) =>
    match s.cells with
    | [.pending j c] =>
      if j = d ∧ typedAt f d (.Option (.Shared a.ty)) = true ∧ s.data.store.ids = [] then
        .ok {data := released s,result := some c}
      else .error .invalid
    | _ => .error .invalid
  | _ => match effect p f a o s k with
    | some t => .ok {data := t}
    | none => .error .invalid

def engine (a : Interface) (o : Heap.Oracle) : Engine State (Option Cell) Full.Fault where
  perform := perform a o
  branch _ _ := .error .invalid
  shape p f t := Full.typed p f t.data.store
  finish p f t c :=
    decide (f.ret = .Option (.Shared a.ty)) && t.cells.isEmpty && t.data.store.ids.isEmpty &&
      c.all fun cell => cell.value.live && fits p false 64 a.ty cell.value
  owned s := s.data.store.ids ++ s.cells.flatMap Entry.ids ++ s.data.stock
  gone s := s.data.store.retired
  held := owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value} {base count : Nat} {r : Inventory} {s t : State}
    {op : StmtKind} {u : Pending} {c : Option Cell}

theorem books (s : State) : (engine a o).books s = s.books :=
  Shared.books (a := a) (o := o) _

theorem Issued.typed (ok : Issued p a o args base u c) :
    (c.all fun cell => cell.value.live && fits p false 64 a.ty cell.value) = true := by
  obtain ⟨x,_,fit,live,result,_⟩ := ok
  cases c with
  | none => rfl
  | some cell =>
    split at result <;> try contradiction
    have eq := Option.some.inj result
    simp [eq,live,fit]

theorem handed {i : Nat} (cells : s.cells = [.pending i c]) :
    (owners c ++ (released s).books).Perm s.books := by
  rw [List.perm_iff_count]
  intro id
  cases c <;> simp [owners,State.books,released,cells,Entry.ids,List.count_append] <;> omega

theorem returned (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s) (ok : complete f a r op = some (u,count)) :
    ∃ c, op = leave u.dst ∧ u.draw < count ∧ s.data.next = base+count ∧
      s.data.store.ids = [] ∧ Issued p a o args base u c ∧
      perform a o p f s op = .ok {data := released s,result := some c} ∧
      Full.final (engine a o) p f s (released s) c := by
  unfold complete at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i held
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨used,rfl,prior,typed⟩,rfl,rfl⟩ := ok
  have left := inv.left
  rw [used] at left
  have gone := Remaining.empty (s := s.data.store) left
  have matched := inv.matched
  rw [held] at matched
  obtain ⟨c,exactCells,issued⟩ := matched.single
  refine ⟨c,rfl,prior,inv.next,gone,issued,?_,inv.left.shaped h good,?_,?_⟩
  · simp [perform,exactCells,typed,gone]
  · simp [engine,h.ret,released,gone,issued.typed]
  rw [books,books]
  have perm := handed exactCells
  exact ⟨perm,perm.nodup_iff.mpr inv.good.owners,List.suffix_refl _⟩

#print axioms returned
end Makoto.S1.HostReserve.Shared.Export
