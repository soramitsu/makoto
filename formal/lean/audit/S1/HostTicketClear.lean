import HostTicketTypes
import HostReadReady

/-! A checked ticket records its index in a Usize local. The host
    writes an i64 status and possibly a byte array or slice. Their
    declarations suffice to rule out every ticket destination conflict. -/
namespace Makoto.S1.HostLive
open Schema Raw Full
set_option autoImplicit false

variable {p : Schema.Program} {f : Func} {s : Store} {st : Static.St}
  {k : StmtKind} {a : Site} {i dst j : Nat} {slot : Option Nat} {args : List Arg}

theorem resultNotUsize (dest : resultSlot f dst = true) :
    ∃ d, f.locals[dst]? = some d ∧ d.ty ≠ .Int .Usize := by
  unfold resultSlot at dest
  split at dest <;> try contradiction
  rename_i d decl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at dest
  exact ⟨d,decl,by rw [dest.1.1.2]; intro h; cases h⟩

theorem outputNotUsize (buf : RandomReady.output f st j = true) :
    ∃ d, f.locals[j]? = some d ∧ d.ty ≠ .Int .Usize := by
  simp only [RandomReady.output,Bool.and_eq_true,Option.any_eq_true] at buf
  obtain ⟨_,d,decl,_,ty⟩ := buf
  exact ⟨d,decl,fun eq => by rw [eq] at ty; contradiction⟩

/-- Applies to arbitrary prepared host instructions, independently of
    the static rule that produced them. -/
theorem preparedDestinations (ok : prepare p f s k = some a) :
    (∃ d, f.locals[a.dst]? = some d ∧ d.ty ≠ .Int .Usize) ∧
    ∀ j, a.slot = some j → ∃ d, f.locals[j]? = some d ∧ d.ty ≠ .Int .Usize := by
  have ready := prepared ok
  refine ⟨resultNotUsize ready.destination,?_⟩
  intro j hj
  obtain ⟨_,_,read,_⟩ := ready.arguments
  have selected := ready.output
  rw [hj] at selected
  obtain ⟨_,_,got⟩ := fromActuals read selected
  obtain ⟨_,_,_,d,decl,_,ty⟩ := readBufferLocal got
  exact ⟨d,decl,by rcases ty with eq | eq <;> rw [eq] <;> intro h <;> cases h⟩

theorem clearOfTypes (types : TicketTypes f s) (dest : resultSlot f dst = true)
    (buf : ∀ j, slot = some j → RandomReady.output f st j = true) :
    clear s dst slot = true := by
  refine List.all_eq_true.mpr ?_
  intro t member
  obtain ⟨u,found,ty⟩ := types t member
  have conflict (notIndex : ∃ d, f.locals[t.dst]? = some d ∧ d.ty ≠ .Int .Usize) :
      False := by
    obtain ⟨d,decl,ne⟩ := notIndex
    rw [found] at decl
    cases decl
    exact ne ty
  refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ?_,bne_iff_ne.mpr ?_⟩
  · intro same
    subst dst
    exact conflict (resultNotUsize dest)
  · intro same
    exact conflict (outputNotUsize (buf t.dst same.symm))

private theorem declared {ts : List ScalarReady.Parameter}
    (ok : ReadReady.arguments p f st j args ts = true) :
    RandomReady.output f st j = true := by
  induction args generalizing ts with
  | nil => cases ts <;> contradiction
  | cons a args ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [ReadReady.arguments,Bool.or_eq_true,Bool.and_eq_true] at ok
      rcases ok with ⟨write,_⟩ | ⟨_,rest⟩
      · unfold ReadReady.writable at write
        split at write <;> try contradiction
        obtain ⟨same,checked⟩ := Bool.and_eq_true_iff.mp write
        rw [← beq_iff_eq.mp same]
        exact checked
      · exact ih rest

theorem readClear (ok : ReadReady.check p f st (.Call (some dst) (.Fn i) args []) = true)
    (types : TicketTypes f s) : clear s dst (ReadReady.slot args) = true := by
  simp only [ReadReady.check,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨j,which,_,_,_,_,⟨⟨⟨_,_⟩,dest⟩,_⟩,checked⟩ := ok
  rw [which]
  refine clearOfTypes (st := st) types dest ?_
  intro l same
  cases same
  exact declared checked

theorem scalarClear (ok : ScalarReady.check p f st (.Call (some dst) (.Fn i) args []) = true)
    (types : TicketTypes f s) : clear s dst none = true := by
  simp only [ScalarReady.check,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,⟨⟨⟨_,_⟩,dest⟩,_⟩,_⟩ := ok
  exact clearOfTypes (st := st) types dest (fun _ h => by contradiction)

#print axioms preparedDestinations
#print axioms clearOfTypes
#print axioms readClear
#print axioms scalarClear
end Makoto.S1.HostLive
