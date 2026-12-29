import DataStaticStep

/-! Destinations of outstanding bounds and range checks. Only these two
    statements introduce tickets. Writes to a local remove its old tickets. -/
namespace Makoto.S1.HostLive
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def TicketTypes (f : Func) (s : Store) : Prop :=
  ∀ t ∈ s.tickets, ∃ d, f.locals[t.dst]? = some d ∧ d.ty = .Int .Usize

namespace TicketTypes
variable {p : Schema.Program} {f : Func} {st u : Static.St} {s t : Store}
  {l : Nat} {q : Place} {x : Full.Value} {o : Operand} {d : Full.Change} {k : StmtKind}

theorem empty (h : s.tickets = []) : TicketTypes f s := by simp [TicketTypes,h]

theorem initial {args : List Full.Value} (ok : Full.init p f args = some s) : TicketTypes f s := by
  simp only [Full.init,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact empty rfl

theorem replaced (h : TicketTypes f s) (ok : s.replace l x = some t) : TicketTypes f t := by
  obtain ⟨_,rfl⟩ := Static.replaced ok
  intro r mem
  exact h r (List.mem_filter.mp mem).1

theorem assigned (h : TicketTypes f s) (ok : Full.assign s q x = some t) : TicketTypes f t := by
  simp only [Full.assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,stored⟩ := ok
  exact h.replaced stored

theorem taken {slice : Bool} (h : TicketTypes f s) (ok : Full.take s q slice = some (x,t)) :
    TicketTypes f t := by
  obtain ⟨_,stored⟩ := takeStored ok
  exact h.replaced stored

theorem given (h : TicketTypes f s) (ok : Full.give s q x = some t) : TicketTypes f t := by
  obtain ⟨_,stored⟩ := giveStored ok
  exact h.replaced stored

theorem dropped (h : TicketTypes f s) (ok : dropAt s q = some t) : TicketTypes f t := by
  simp only [dropTakes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨v,w⟩,take,rfl⟩ := ok
  have kept := h.taken take
  exact kept

theorem read (h : TicketTypes f s) (ok : readOperand s o = some (x,t)) : TicketTypes f t := by
  cases o <;> simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  case Move =>
    obtain ⟨_,_,_,stored,_,rfl⟩ := ok
    exact h.replaced stored
  case Copy => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact h
  case Const => obtain ⟨_,_,_,rfl⟩ := ok; exact h

theorem reads {os : List Operand} {xs : List Full.Value} (h : TicketTypes f s)
    (ok : readAll s os = some (xs,t)) : TicketTypes f t := by
  induction os generalizing s xs with
  | nil => cases ok; exact h
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨_,_⟩,first,⟨_,_⟩,rest,_,rfl⟩ := ok
    exact ih (h.read first) rest

theorem computed {rv : Rvalue} (h : TicketTypes f s) (ok : compute s rv = .ok (x,t)) :
    TicketTypes f t := by
  cases rv <;> simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok
  case Use | Coerce => exact h.read ok
  case Unary | Repeat =>
    obtain ⟨⟨_,_⟩,one,_,_,_,rfl⟩ := ok
    exact h.read one
  case Binary =>
    obtain ⟨⟨_,_⟩,one,⟨_,_⟩,two,_,_,_,rfl⟩ := ok
    exact (h.read one).read two
  case Cast =>
    obtain ⟨⟨_,_⟩,one,done⟩ := ok
    split at done <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at done
    obtain ⟨_,_,_,rfl⟩ := done
    exact h.read one
  case Load | Tag => obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact h
  case Len => obtain ⟨_,_,_,rfl⟩ := ok; exact h
  case None => cases ok; exact h
  case Some =>
    obtain ⟨⟨_,_⟩,one,_,rfl⟩ := ok
    exact h.read one
  case Unbox | Unpack =>
    split at ok <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨pair,one,done⟩ := ok
    split at done <;> try contradiction
    cases done
    have kept := h.read one
    exact kept
  all_goals
    obtain ⟨⟨_,_⟩,many,_,rfl⟩ := ok
    exact h.reads many

theorem bound {ps : List Part} (h : TicketTypes f s) (ok : bindAll s ps = some t) : TicketTypes f t := by
  induction ps generalizing s with
  | nil => cases ok; exact h
  | cons pair ps ih =>
    obtain ⟨b,v⟩ := pair
    cases b with
    | none => exact ih h ok
    | some l =>
      simp only [bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,one,rest⟩ := ok
      exact ih (h.assigned one) rest

theorem branch (h : TicketTypes f s) (ok : Full.branch s o = .ok d) : TicketTypes f d.data := by
  simp only [Full.branch,bindOk,mustOk] at ok
  obtain ⟨pair,one,done⟩ := ok
  split at done <;> try contradiction
  cases done
  exact h.read one

theorem selected {ps : List Pattern} (h : TicketTypes f s) (ok : Full.select s o ps = .ok d) :
    TicketTypes f d.data := by
  simp only [Full.select,bindOk,mustOk,pureOk] at ok
  obtain ⟨⟨_,r⟩,one,⟨_,xs⟩,_,_,written,rfl⟩ := ok
  have kept := h.read one
  exact bound (s := {r with retired := lost xs ++ r.retired}) kept written

/-- Only the two forms that create tickets need type information. -/
def slot (f : Func) (l : Nat) : Prop := ∃ d, f.locals[l]? = some d ∧ d.ty = .Int .Usize

def destinations (f : Func) : StmtKind → Prop
  | .BoundsCheck dst _ _ => slot f dst
  | .RangeCheck _ _ _ a b => slot f a ∧ slot f b
  | _ => True

private theorem declared (ok : Static.bind p f st l (.Int .Usize) = some u) : slot f l := by
  simp only [Static.bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨d,decl,_,⟨type,_⟩,_⟩ := ok
  exact ⟨d,decl,type⟩

theorem checked (ok : Static.atomic p f st k = some u) : destinations f k := by
  cases k <;> try exact True.intro
  all_goals simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  case BoundsCheck =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,written,_⟩ := ok
    exact declared written
  case RangeCheck =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,second,_⟩ := ok
    exact ⟨declared first,declared second⟩

theorem recorded {w : Row} {pairs : List (Nat × Nat)} (h : TicketTypes f s)
    (declared : ∀ e ∈ pairs, slot f e.1) :
    TicketTypes f {s with tickets := records q w pairs ++ s.tickets} := by
  intro ticket member
  rcases List.mem_append.mp member with added | old
  · obtain ⟨e,inList,dest⟩ := Static.recordsDst added
    rw [dest]
    exact declared e inList
  · exact h ticket old

/-- Preservation through ordinary statements and control transfers, given
    just the declarations that the corresponding check can record. -/
theorem perform (h : TicketTypes f s) (types : destinations f k) (ok : Full.perform f s k = .ok d) :
    TicketTypes f d.data := by
  cases k <;> try contradiction
  case If => exact h.branch ok
  case Switch => exact h.selected ok
  all_goals
    first
    | cases ok; exact h
    | simp only [Full.perform,bindOk,mustOk,pureOk,reqOk] at ok
  case Let =>
    obtain ⟨⟨_,_⟩,made,_,store,rfl⟩ := ok
    exact (h.computed made).assigned store
  case Assign =>
    obtain ⟨_,_,_,_,⟨_,_⟩,one,_,store,rfl⟩ := ok
    exact (h.read one).assigned store
  case Drop =>
    obtain ⟨_,drop,rfl⟩ := ok
    exact h.dropped drop
  case VariantCheck =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
    exact h
  case Return arg =>
    cases arg with
    | none => cases ok; exact h
    | some =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨_,_⟩,one,rfl⟩ := ok
      exact h.read one
  case BoundsCheck =>
    obtain ⟨_,_,_,one,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,_,store,rfl⟩ := done
    apply ((h.read one).assigned store).recorded
    intro e mem
    rw [List.mem_singleton.mp mem]
    exact types
  case RangeCheck =>
    simp only [Full.measure,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,one,done⟩ := ok
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,two,done⟩ := done
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,_,_,_,first,_,second,rfl⟩ := done
    apply ((((h.read one).read two).assigned first).assigned second).recorded
    intro e mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact types.1
    · exact types.2

theorem atomic (h : TicketTypes f s) (accepted : Static.atomic p f st k = some u)
    (ran : Full.perform f s k = .ok d) : TicketTypes f d.data :=
  h.perform (checked accepted) ran

#print axioms initial
#print axioms branch
#print axioms perform
#print axioms atomic
end TicketTypes
end Makoto.S1.HostLive
