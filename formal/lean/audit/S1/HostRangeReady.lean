import HostScalarReady
import HostQuestionRangeLoan

/-! A shared whole-local byte range can be prepared using the recorded
    static range. Its two live tickets come from Models. Ticket safety
    at the status destination is still checked separately. -/
namespace Makoto.S1.HostLive.RangeReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def extent : Schema.Ty → Option Nat
  | .Array _ n => some n
  | _ => none

def measured (f : Func) (st : Static.St) (r lo hi : Nat) : Bool :=
  RandomReady.output f st r && HostQuestions.indexLocal f lo && HostQuestions.indexLocal f hi &&
    lo != hi && (f.locals[r]?).any (fun d =>
      st.index.contains (.Range lo hi,⟨r,[]⟩,extent d.ty))

def argument (p : Schema.Program) (f : Func) (st : Static.St)
    (a : Arg) (t : ScalarReady.Parameter) : Bool :=
  ScalarReady.argument p f st a t || match a,t with
    | .Shared ⟨r,[.Range lo hi]⟩,(.Ref,.Slice (.Int .U8)) => measured f st r lo hi
    | _,_ => false

def arguments (p : Schema.Program) (f : Func) (st : Static.St) :
    List Arg → List ScalarReady.Parameter → Bool
  | [],[] => true
  | a::args,t::ts => argument p f st a t && arguments p f st args ts
  | _,_ => false

def check (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Bool
  | .Call (some dst) (.Fn i) args [] =>
    (p.fns[i]?).any fun g => (HostDispatch.metadata g).any fun op =>
      HostSignatures.accepts op g && g.effects.all (fun e => f.effects.contains e) &&
      resultSlot f dst && independent f args dst none &&
      arguments p f st args (HostSignatures.params op)
  | _ => false

abbrev ticketSafe := ScalarReady.ticketSafe

variable {p : Schema.Program} {f : Func} {st : Static.St} {s : Store}
  {r lo hi dst i : Nat} {k : StmtKind} {args : List Arg} {ts : List ScalarReady.Parameter}

private theorem indexValue {n : Nat} (ok : s.nat i = some n) :
    s.locals[i]? = some (number n .Usize) := by
  simp only [Store.nat,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨v,found,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at rest
  obtain ⟨_,positive,rfl⟩ := rest
  simpa [number,Int.toNat_of_nonneg positive] using found

/-- Read the two ordered endpoints at this root and the current width.
    The recorded length may be dynamic for a slice. -/
theorem recorded (model : Static.Models p f st s) (ok : measured f st r lo hi = true) :
    ∃ bs, ∃ i j : Nat, ByteLocal f s r bs ∧
      s.locals[lo]? = some (number i .Usize) ∧ s.locals[hi]? = some (number j .Usize) ∧
      Data.Ticket.mk r [] lo bs.length i ∈ s.tickets ∧
      Data.Ticket.mk r [] hi bs.length j ∈ s.tickets ∧ i ≤ j ∧ j ≤ bs.length := by
  simp only [measured,Bool.and_eq_true,Option.any_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨output,_⟩,_⟩,_⟩,d,decl,entry⟩ := ok
  obtain ⟨bs,base⟩ := RandomReady.whole model output
  have shape : ∀ n, extent d.ty = some n → (HostLive.encode bs).children.length = n := by
    obtain ⟨_,_,_,same,_,ty⟩ := base
    rw [decl] at same
    cases same
    rcases ty with ty | ty <;> simp [ty,extent,HostLive.encode,Full.Value.children]
  have marks := Static.recalled model entry base.1 Static.Walk.here rfl rfl shape
  have len : (HostLive.encode bs).children.length = bs.length := by
    simp [HostLive.encode,Full.Value.children]
  rw [len] at marks
  obtain ⟨i,j,left,right,first,last,bounds⟩ := marks
  exact ⟨bs,i,j,base,indexValue left,indexValue right,first,last,bounds⟩

theorem readRange (model : Static.Models p f st s) (typed' : Full.typed p f s = true)
    (ok : measured f st r lo hi = true) :
    ∃ bs, ∃ i j : Nat, ByteLocal f s r bs ∧ i ≤ j ∧ j ≤ bs.length ∧
      readArg p f s (.Shared ⟨r,[.Range lo hi]⟩) = some (.shared ((bs.take j).drop i)) ∧
      Full.view s ⟨r,[.Range lo hi]⟩ true = some (HostLive.encode ((bs.take j).drop i)) := by
  obtain ⟨bs,i,j,base,left,right,first,last,order,limit⟩ := recorded model ok
  simp only [measured,Bool.and_eq_true] at ok
  have got := HostQuestions.sharedAfter p base typed' ok.1.1.1.2 ok.1.1.2 left right
    (by simpa using first) (by simpa using last) (by omega)
  simp only [Int.toNat_natCast] at got
  refine ⟨bs,i,j,base,order,limit,got,?_⟩
  rcases readShared got with ⟨_,eq,seen,_⟩ | ⟨_,bad,_⟩
  · cases eq
    exact seen
  · contradiction

theorem argumentReady {a : Arg} {t : ScalarReady.Parameter} (model : Static.Models p f st s)
    (typed' : Full.typed p f s = true) (checked : argument p f st a t = true) :
    ∃ x, readArg p f s a = some x ∧ x.param = t ∧ x.output = none := by
  rcases Bool.or_eq_true_iff.mp checked with plain | range
  · exact ScalarReady.argumentReady model plain
  · split at range <;> try contradiction
    obtain ⟨_,_,_,_,_,_,got,_⟩ := readRange model typed' range
    exact ⟨_,got,rfl,rfl⟩

theorem argumentsReady (model : Static.Models p f st s) (typed' : Full.typed p f s = true)
    (checked : arguments p f st args ts = true) :
    ∃ xs, args.mapM (readArg p f s) = some xs ∧ xs.map Actual.param = ts ∧
      xs.filterMap Actual.output = [] := by
  induction args generalizing ts with
  | nil => cases ts <;> first | exact ⟨[],rfl,rfl,rfl⟩ | contradiction
  | cons a rest ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨x,got,param,no⟩ := argumentReady model typed' one
      obtain ⟨xs,tail,params,none⟩ := ih more
      exact ⟨x::xs,by simp [got,tail],by simp [param,params],by simp [no,none]⟩

theorem prepareCall (ok : check p f st (.Call (some dst) (.Fn i) args []) = true)
    (model : Static.Models p f st s) (typed' : Full.typed p f s = true) (tickets : clear s dst none = true) :
    ∃ op xs, prepare p f s (.Call (some dst) (.Fn i) args []) = some ⟨op,dst,i,xs,none,[]⟩ := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨g,decl,op,metadata,⟨⟨⟨sig,eff⟩,slot⟩,apart⟩,checked⟩ := ok
  obtain ⟨xs,read,layout,noOutput⟩ := argumentsReady model typed' checked
  refine ⟨op,xs,?_⟩
  have selected : selectOutput xs = some (none,[]) := by simp only [selectOutput,noOutput]
  simp only [prepare,inspect,decl,metadata,sig,eff,slot,RandomReady.destination model slot,
    read,layout,selected,apart,tickets,Option.bind_eq_bind,Option.bind_some,Bool.true_and,
    guard,if_true,Option.pure_def]

theorem prepareOfCheck (ok : check p f st k = true) (model : Static.Models p f st s)
    (typed' : Full.typed p f s = true) (tickets : ticketSafe k s = true) :
    ∃ a, prepare p f s k = some a ∧ a.slot = none ∧ a.old = [] := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨op,xs,done⟩ := prepareCall ok model typed' tickets
  exact ⟨_,done,rfl,rfl⟩

#print axioms recorded
#print axioms readRange
#print axioms prepareOfCheck
end Makoto.S1.HostLive.RangeReady
