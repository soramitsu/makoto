import HostTypedSpawn

/-! The residual activation retains every local except the moved slots.
    Count owners over the whole stack, excluding borrowed views by the
    same convention as the ordinary calls engine. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Calls.State} {u t : Store}
    {ops : List Schema.Operand} {args : List Raw.Full.Value} {i : Nat}

theorem cleared (read : readAll u ops = some (args,t)) (taken : i ∈ ops.flatMap Calls.moved) :
    t.locals[i]? = some Raw.Full.empty := by
  induction ops generalizing u args with
  | nil => contradiction
  | cons op tail ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨⟨v,w⟩,first,⟨vs,_⟩,rest,rfl,rfl⟩ := read
    by_cases late : i ∈ tail.flatMap Calls.moved
    · exact ih rest late
    rw [(Calls.operandsSame late rest).2]
    have early := (List.mem_append.mp taken).resolve_right late
    cases op <;> simp [Calls.moved] at early
    subst i
    simp only [readOperand,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Calls.guarded] at first
    obtain ⟨_,_,_,⟨_,room,rfl⟩,_,rfl⟩ := first
    exact List.getElem?_set_self room

theorem tickets (read : readAll u ops = some (args,t))
    (clear : ∀ a ∈ u.tickets, a.dst ∉ ops.flatMap Calls.moved) : t.tickets = u.tickets := by
  induction ops generalizing u args with
  | nil => cases read; rfl
  | cons op tail ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨⟨v,w⟩,first,⟨vs,_⟩,rest,rfl,rfl⟩ := read
    have fixed : w.tickets = u.tickets := by
      cases op <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
      case Const => obtain ⟨_,_,_,rfl⟩ := first; rfl
      case Copy => obtain ⟨_,_,_,_,_,rfl⟩ := first; rfl
      case Move i =>
        obtain ⟨_,_,_,stored,_,rfl⟩ := first
        simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at stored
        obtain ⟨_,_,rfl⟩ := stored
        apply List.filter_eq_self.mpr
        intro a mem
        exact bne_iff_ne.mpr fun eq =>
          clear a mem (List.mem_append.mpr (.inl (by simp [Calls.moved,eq])))
    refine (ih rest ?_).trans fixed
    intro a mem hit
    exact clear a (fixed ▸ mem) (List.mem_append.mpr (.inr hit))

theorem width (read : readAll u ops = some (args,t)) : t.locals.length = u.locals.length := by
  obtain ⟨_,far⟩ := Calls.outside (ops.flatMap Calls.moved)
  exact (Calls.operandsSame far read).1

theorem shape (good : Calls.shape p s = true)
    (read : readAll s.live.store ops = some (args,t)) : Calls.shape p (after s t) = true := by
  simp only [Calls.shape,after,Calls.State.acts,List.all_cons,Bool.and_eq_true] at good ⊢
  refine ⟨?_,good.2⟩
  have here := good.1
  cases fn : p.fns[s.live.fid]? with
  | none => rw [fn] at here; contradiction
  | some f =>
    rw [fn] at here
    simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at here ⊢
    refine ⟨(width read).trans here.1,?_⟩
    intro i v d slot decl
    by_cases moved : i ∈ ops.flatMap Calls.moved
    · have eq := Option.some.inj (slot.symm.trans (cleared read moved))
      subst v
      simp [fits]
    rw [(Calls.operandsSame moved read).2] at slot
    exact here.2 i v d slot decl

theorem partition (read : readAll s.live.store ops = some (args,t))
    (clear : ∀ i ∈ s.live.views, i ∉ ops.flatMap Calls.moved) :
    (Calls.engine.books (after s t) ++ args.flatMap Raw.Full.Value.owners).Perm
      (Calls.engine.books s) := by
  apply List.perm_iff_count.mpr
  intro a
  have sum := Calls.kept (a := a) (x := s.live) (k := 0) (width read)
    (fun i mem => (Calls.operandsSame (clear i mem) read).2)
    (by simpa using (operandsCount a read).1 :
      t.inventory.count a + (args.flatMap Raw.Full.Value.owners).count a =
        s.live.store.inventory.count a + 0)
  rw [List.count_append,Calls.booksCount,Calls.booksCount]
  simp only [after,Calls.State.acts,Calls.totalCons]
  omega

#print axioms cleared
#print axioms tickets
#print axioms width
#print axioms shape
#print axioms partition
end Makoto.S1.Cooperative.Network.Typed.Spawn
