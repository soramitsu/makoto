import HostProjectedStore

/-! Re-read the selected vector and any nonoverlapping sibling
    through the ordinary DataFull path resolver. Both the indices
    and their tickets have to survive both writes. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {r : Plan} {x : Input} {d : Decision} {v : Full.Value} {pi : List Nat}

theorem Wrote.follow (write : Wrote s t r x d fresh)
    (distinct : r.target.localId ≠ r.dst) (same : q.localId = r.target.localId)
    (root : Static.mentions q.localId q.proj = false)
    (slot : Static.mentions r.dst q.proj = false)
    (prior : locate s q = some (x.container,pi,v))
    (far : ¬ x.path <+: pi ∨ x.path = pi) :
    ∃ w y, locate t q = some (w,pi,y) ∧
      patch x.path x.container (x.after r d fresh) = some w ∧
      Static.Touched x.path pi v (x.after r d fresh) y := by
  obtain ⟨w,a,b,patched,put,out,rfl⟩ := write
  obtain ⟨y,go,seen⟩ := Static.through (Static.locatedWalk prior) patched far
  rw [same] at root
  have first := Static.carried go (Static.agreeAll put root)
  have second := Static.carried first (Static.agreeAll out slot)
  let z := {b with retired := dead (x.site r) d ++ b.retired}
  have final := Static.carried (t := z) second (fun _ _ => ⟨rfl,fun _ _ => Iff.rfl⟩)
  have found : z.locals[q.localId]? = some w := by
    change b.locals[q.localId]? = some w
    rw [same,Static.slotNe out distinct,Static.slotEq put]
  refine ⟨w,y,?_,patched,seen⟩
  change locate z q = _
  simp [locate,found,Static.resolves final (Static.locatedSingle prior),Static.reads final]

theorem Rule.vector (rule : Rule p f st k r u) (ready : Ready p s r x)
    (write : Wrote s t r x d fresh) :
    ∃ w, locate t r.target = some (w,x.path,x.after r d fresh) ∧
      patch x.path x.container (x.after r d fresh) = some w := by
  obtain ⟨_,fill,_⟩ := rule.update
  simp only [Static.St.fill,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at fill
  have free : Static.mentions r.target.localId r.target.proj = false := by
    simpa using (Bool.and_eq_true_iff.mp fill.choose_spec.1).1
  obtain ⟨w,y,found,patching,_⟩ := write.follow rule.distinct rfl free
    rule.independent ready.found (.inr rfl)
  cases (written patching).symm.trans (atPlace found).2
  exact ⟨w,found,patching⟩

theorem Rule.sibling (rule : Rule p f st k r u) (write : Wrote s t r x d fresh)
    (same : q.localId = r.target.localId) (root : Static.mentions q.localId q.proj = false)
    (slot : Static.mentions r.dst q.proj = false)
    (prior : locate s q = some (x.container,pi,v))
    (apart : ¬ x.path <+: pi) (above : ¬ pi <+: x.path) :
    ∃ w, locate t q = some (w,pi,v) := by
  obtain ⟨w,y,found,_,touch⟩ := write.follow rule.distinct same root slot prior (.inl apart)
  rcases touch with rfl|⟨tail,eq,_⟩
  · exact ⟨w,found⟩
  exact (above ⟨tail,eq.symm⟩).elim

theorem Wrote.slots (write : Wrote s t r x d fresh) :
    t.locals[r.dst]? = some (bit d.ok) ∧
    (∀ j, j ≠ r.dst → j ≠ r.target.localId → t.locals[j]? = s.locals[j]?) ∧
    t.retired = dead (x.site r) d ++ s.retired ∧
    t.tickets = (s.tickets.filter (·.dst != r.target.localId)).filter (·.dst != r.dst) := by
  obtain ⟨w,a,b,_,put,out,rfl⟩ := write
  refine ⟨Static.slotEq (t := b) out,fun _ n m => (Static.slotNe (t := b) out n).trans (Static.slotNe put m),?_⟩
  obtain ⟨_,rfl⟩ := Static.replaced out
  obtain ⟨_,rfl⟩ := Static.replaced put
  exact ⟨rfl,rfl⟩

#print axioms Wrote.follow
#print axioms Rule.vector
#print axioms Rule.sibling
#print axioms Wrote.slots
end Makoto.S1.HostReserve.Projected
