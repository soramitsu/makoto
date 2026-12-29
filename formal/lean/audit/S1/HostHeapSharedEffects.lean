import HostHeapSharedState

/-! Use the decoded Shared effects and the ordinary unit-return rule
    in Full.drive. Pending cells, payload owners, the supply and retired
    names all contribute to the engine's ownership inventory. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Result := Outcome Window State Full.Value Full.Fault

def perform (a : Interface) (o : Heap.Oracle) (p : Schema.Program) (f : Func) (s : State)
    (k : StmtKind) : Except Full.Fault (Reply State Full.Value) :=
  match k with
  | .Return none => do
    let d ← Full.perform f s.data.store k
    return {data := {s with data := {s.data with store := d.data}},result := d.result,advice := d.advice}
  | _ => match effect p f a o s k with
    | some t => .ok {data := t}
    | none => .error .invalid

def engine (a : Interface) (o : Heap.Oracle) : Engine State Full.Value Full.Fault where
  perform := perform a o
  branch _ _ := .error .invalid
  shape p f t := Full.typed p f t.data.store
  finish p f t v := t.cells.isEmpty && Full.finish p f t.data.store v
  owned s := s.data.store.ids ++ s.cells.flatMap Entry.ids ++ s.data.stock
  gone s := s.data.store.retired
  held := Full.Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Route}
    {n id : Nat} {ids : List Nat} {o : Heap.Oracle} {x : Full.Value}

theorem books (s : State) : (engine a o).books s = s.books := by
  simp only [Engine.books,engine,State.books,Store.inventory,List.append_assoc]

theorem make (ok : select p f a = some r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) :
    effect p f a o (start x n (id::ids)) (request r.callee) = some (pending o x n id ids) := by
  obtain ⟨sig',_,_,linked⟩ := selection ok
  obtain ⟨_,eff,slot,_⟩ := parts sig'
  have read : readOperand (start x n (id::ids)).data.store (.Move 0) = some (x,data empty) := by
    simp [start,data,readOperand,load,locate,resolve,Full.get,live,Store.replace,guard]
  have slotOk : free (start x n (id::ids)) 1 = true := by rfl
  have awayOk : away (start x n (id::ids)) 1 (.Move 0) = true := by rfl
  simp only [effect,request,linked,eff,slot,read,allocate,slotOk,awayOk]
  cases h : o n <;>
    simp [start,pending,h,fit,data,Heap.run,drawn,denied,guard]

theorem release (ok : signature p f a = true) :
    effect p f a o (pending o x n id ids) dispose = some (stop o x n id ids) := by
  have ty := (parts ok).2.2.1
  cases h : o n <;>
    simp [effect,dispose,ty,pending,h,drawn,denied,drop,SharedHeap.pick,Entry.roots,
      remove,SharedHeap.rest,retire,Entry.ids,Cell.ids,stop,start,data,guard]

theorem ends (ok : signature p f a = true) :
    (engine a o).finish p f (stop o x n id ids) Full.unit = true := by
  have ret := (parts ok).1
  simp [engine,Full.finish,ret,stop,data,Store.ids,Value.owners,Full.empty,Full.unit,Kind.owns,
    Full.fits,Value.live,Value.every,filled]

theorem shaped (ok : signature p f a = true) {t : State}
    (emptySlots : t.data.store.locals = [empty,empty]) :
    Full.typed p f t.data.store = true := by
  have len := (parts ok).2.2.2
  obtain ⟨u,us,first⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < f.locals.length))
  rw [first,List.length_cons] at len
  obtain ⟨v,rest⟩ := List.length_eq_one_iff.mp (by omega : us.length = 1)
  simp [Full.typed,first,rest,emptySlots,Full.empty,Full.fits]

theorem ownership (ok : select p f a = some r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) (initial : Good (start x n (id::ids))) :
    Full.valid (engine a o) p f (start x n (id::ids)) (pending o x n id ids) ∧
    Full.valid (engine a o) p f (start x n (id::ids)) (stop o x n id ids) ∧
    Full.final (engine a o) p f (start x n (id::ids)) (stop o x n id ids) Full.unit := by
  have sig' := (selection ok).1
  have first := effectKept initial (make (o := o) ok fit live)
  have both := first.trans (effectKept first.1 (release sig'))
  have one : Full.typed p f (pending o x n id ids).data.store = true := by
    apply shaped (t := pending o x n id ids) sig'
    unfold pending
    split <;> rfl
  have two : Full.typed p f (stop o x n id ids).data.store = true :=
    shaped (t := stop o x n id ids) sig' rfl
  have empty : (engine a o).held Full.unit = [] := by simp [engine,Full.unit,Value.owners,Kind.owns]
  unfold Full.valid Full.final
  simp only [books,empty,List.nil_append]
  exact ⟨⟨one,first.2,first.1.owners,List.nil_suffix⟩,
    ⟨two,both.2,both.1.owners,List.nil_suffix⟩,
    ⟨two,ends sig',both.2,both.1.owners,List.nil_suffix⟩⟩

#print axioms make
#print axioms release
#print axioms ownership

end Makoto.S1.HostReserve.Shared
