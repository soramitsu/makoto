import HostScalarReady

/-! A single writable byte array or slice, at any position in a
    direct host call. The other arguments follow the read-only rule.
    Static preparation does not predict a successful reply. -/
namespace Makoto.S1.HostLive.ReadReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000

def slot : List Arg → Option Nat
  | .Mut ⟨j,[]⟩ :: _ => some j
  | _ :: args => slot args
  | [] => none

def writable (f : Func) (st : Static.St) (j : Nat) : Arg → ScalarReady.Parameter → Bool
  | .Mut ⟨l,[]⟩,(.RefMut,.Slice (.Int .U8)) => l == j && RandomReady.output f st l
  | _,_ => false

def arguments (p : Schema.Program) (f : Func) (st : Static.St) (j : Nat) :
    List Arg → List ScalarReady.Parameter → Bool
  | a::args,t::ts =>
    (writable f st j a t && ScalarReady.arguments p f st args ts) ||
    (ScalarReady.argument p f st a t && arguments p f st j args ts)
  | _,_ => false

def check (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Bool
  | .Call (some dst) (.Fn i) args [] =>
    (slot args).any fun j =>
    (p.fns[i]?).any fun g => (HostDispatch.metadata g).any fun op =>
      HostSignatures.accepts op g && g.effects.all (fun e => f.effects.contains e) &&
      resultSlot f dst && independent f args dst (some j) &&
      arguments p f st j args (HostSignatures.params op)
  | _ => false

def ticketSafe (k : StmtKind) (s : Store) : Bool :=
  match k with
  | .Call (some dst) (.Fn _) args [] => clear s dst (slot args)
  | _ => false

variable {p : Schema.Program} {f : Func} {st : Static.St} {s : Store}
  {j dst i : Nat} {k : StmtKind} {args : List Arg} {ts : List ScalarReady.Parameter}

theorem writableReady {a : Arg} {t : ScalarReady.Parameter} (model : Static.Models p f st s)
    (checked : writable f st j a t = true) :
    ∃ bs, readArg p f s a = some (.buffer j bs) ∧ (Actual.buffer j bs).param = t := by
  unfold writable at checked
  split at checked <;> try contradiction
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp checked
  have eq := beq_iff_eq.mp same
  subst j
  obtain ⟨bs,root⟩ := RandomReady.whole model ok
  exact ⟨bs,readWhole root p,rfl⟩

/-- Exactly one output, at the selected position. No other argument
    produces a write-back destination. -/
theorem argumentsReady (model : Static.Models p f st s)
    (checked : arguments p f st j args ts = true) :
    ∃ xs bs, args.mapM (readArg p f s) = some xs ∧ xs.map Actual.param = ts ∧
      xs.filterMap Actual.output = [(j,bs)] := by
  induction args generalizing ts with
  | nil => cases ts <;> contradiction
  | cons a args ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [arguments,Bool.and_eq_true,Bool.or_eq_true] at checked
      rcases checked with ⟨write,rest⟩ | ⟨one,rest⟩
      · obtain ⟨bs,head,param⟩ := writableReady model write
        obtain ⟨xs,tail,layout,none⟩ := ScalarReady.argumentsReady model rest
        exact ⟨.buffer j bs::xs,bs,by simp [head,tail],by simp [param,layout],
          by simp [Actual.output,none]⟩
      · obtain ⟨x,head,param,none⟩ := ScalarReady.argumentReady model one
        obtain ⟨xs,bs,tail,layout,buf⟩ := ih rest
        exact ⟨x::xs,bs,by simp [head,tail],by simp [param,layout],by simp [none,buf]⟩

theorem prepareCall (ok : check p f st (.Call (some dst) (.Fn i) args []) = true)
    (model : Static.Models p f st s) (tickets : clear s dst (slot args) = true) :
    ∃ op xs j bs, slot args = some j ∧
      prepare p f s (.Call (some dst) (.Fn i) args []) =
        some ⟨op,dst,i,xs,some j,bs⟩ := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨j,which,g,decl,op,metadata,⟨⟨⟨sig,eff⟩,dest⟩,apart⟩,checked⟩ := ok
  obtain ⟨xs,bs,read,layout,buf⟩ := argumentsReady model checked
  rw [which] at tickets
  refine ⟨op,xs,j,bs,which,?_⟩
  have selected : selectOutput xs = some (some j,bs) := by simp only [selectOutput,buf]
  simp only [prepare,inspect,decl,metadata,sig,eff,dest,RandomReady.destination model dest,
    read,layout,selected,apart,tickets,Option.bind_eq_bind,Option.bind_some,Bool.true_and,
    guard,if_true,Option.pure_def]

theorem prepareOfCheck (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) :
    ∃ a j, prepare p f s k = some a ∧ a.slot = some j := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨op,xs,j,bs,_,done⟩ := prepareCall ok model tickets
  exact ⟨_,j,done,rfl⟩

theorem progress (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) (obs : Host.Observe Inputs) (w : Effects.World) :
    ∃ r out u, step p f k obs s w r = some (out,u) := by
  obtain ⟨_,_,done,_⟩ := prepareOfCheck ok model tickets
  exact HostLive.progress done obs w

#print axioms prepareCall
#print axioms prepareOfCheck
#print axioms progress
end Makoto.S1.HostLive.ReadReady
