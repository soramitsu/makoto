import HostProjectedPath

/-! Growth retires only the old backing name and uses one fresh
    name. Element owners and the lengths of enclosing slices survive. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {r : Plan} {x : Input} {d : Decision}

structure Access (s : Store) (r : Plan) (x : Input) : Prop where
  found : locate s r.target = some (x.container,x.path,x.before)
  distinct : r.target.localId ≠ r.dst
  blank : ∃ v, s.locals[r.dst]? = some v ∧ v.owners = []

theorem Rule.access (rule : Rule p f st k r u) (model : Static.Models p f st s)
    (ready : Ready p s r x) : Access s r x :=
  ⟨ready.found,rule.distinct,(rule.blank model).2⟩

theorem Access.inventory (access : Access s r x)
    (write : Wrote s t r x d fresh) (j : Nat) :
    t.inventory.count j = s.inventory.count j + (if d.grew then [fresh] else []).count j := by
  obtain ⟨v,bitAt,free⟩ := access.blank
  obtain ⟨root,before⟩ := atPlace access.found
  obtain ⟨w,a,b,patching,put,out,rfl⟩ := write
  have at' : a.locals[r.dst]? = some v := (Static.slotNe put access.distinct.symm).trans bitAt
  have change := patchCount j before patching
  obtain ⟨outer,next⟩ := replaceCount j root put
  obtain ⟨answer,last⟩ := replaceCount j at' out
  have clean : (bit d.ok).owners = [] := by simp [bit,Full.Value.owners,Kind.owns]
  simp only [free,clean,List.count_nil] at answer
  change (dead (x.site r) d ++ b.retired ++ b.ids).count j = _
  cases grew : d.grew <;>
    simp only [Input.before,Input.after,Input.site,dead,name,grew,Bool.false_eq_true,
      if_false,if_true,Store.inventory,List.count_append,Site.value,Full.Value.owners,
      Kind.owns,Option.toList_some,List.count_nil,List.nil_append,last,next] at change ⊢ <;> omega

theorem Access.stock (access : Access s r x)
    (write : Wrote s t r x d fresh) (ids : List Nat) :
    (t.inventory ++ (if d.grew then ids else fresh::ids)).Perm
      (s.inventory ++ fresh::ids) := by
  apply List.perm_iff_count.mpr
  intro j
  rw [List.count_append,List.count_append,access.inventory write]
  cases d.grew <;> simp [List.count_cons] <;> omega

theorem Rule.fixed (rule : Rule p f st k r u) (model : Static.Models p f st s)
    (ready : Ready p s r x) (write : Wrote s t r x d fresh) :
    Calls.Fixed p f s t := by
  obtain ⟨⟨dest,dst,ty⟩,_⟩ := rule.blank model
  obtain ⟨root,before⟩ := atPlace ready.found
  obtain ⟨w,a,b,patching,put,out,rfl⟩ := write
  intro j decl slot sliced
  have one : Calls.Stays j s a := by
    apply Calls.putStays put
    intro eq
    subst j
    cases path : x.path with
    | nil =>
      rw [path,Full.get] at before
      have has := model.typed _ _ _ root slot
      rw [← Static.stripHas (n := 64),Option.some.inj before] at has
      unfold Static.sliced at sliced
      split at sliced <;> try contradiction
      rename_i cut
      rw [cut] at has
      cases has
    | cons _ _ =>
      rw [path] at patching
      obtain ⟨kind,len⟩ := Static.relabel patching
      exact .inr ⟨_,root,kind.symm,len.symm⟩
  have two : Calls.Stays j a b := by
    apply Calls.putStays out
    intro eq
    subst j
    cases dst.symm.trans slot
    rw [ty] at sliced
    contradiction
  exact one.trans two

theorem Wrote.tickets (write : Wrote s t r x d fresh) (typed : TicketTypes f s) :
    TicketTypes f t := by
  intro e mem
  rw [write.slots.2.2.2] at mem
  exact typed e (List.mem_filter.mp (List.mem_filter.mp mem).1).1

#print axioms Rule.access
#print axioms Access.inventory
#print axioms Access.stock
#print axioms Rule.fixed
#print axioms Wrote.tickets
end Makoto.S1.HostReserve.Projected
