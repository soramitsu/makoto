import HostRandomReady

/-! Static preparation of a host call returning a scalar. No writable
    arguments are allowed. Shared byte inputs can be whole locals or
    constant arrays. A slice projection needs additional ticket checks
    and is outside this rule. -/
namespace Makoto.S1.HostLive.ScalarReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Parameter := ParamMode × Schema.Ty

def argument (p : Schema.Program) (f : Func) (st : Static.St) : Arg → Parameter → Bool
  | .Value o, (.Value,.Int t) => RandomReady.scalar f st t o
  | .Shared ⟨j,[]⟩, (.Ref,.Slice (.Int .U8)) => RandomReady.output f st j
  | .Const i, (.Ref,.Slice (.Int .U8)) => (Constant.bytes p i).isSome
  | _,_ => false

def arguments (p : Schema.Program) (f : Func) (st : Static.St) :
    List Arg → List Parameter → Bool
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

def ticketSafe (k : StmtKind) (s : Store) : Bool :=
  match k with
  | .Call (some dst) (.Fn _) _ [] => clear s dst none
  | _ => false

variable {p : Schema.Program} {f : Func} {st : Static.St} {s : Store}
  {j dst i : Nat} {k : StmtKind} {args : List Arg} {ts : List Parameter}

theorem readSharedWhole {bs : Host.Bytes} (localBytes : ByteLocal f s j bs) (p : Schema.Program) :
    readArg p f s (.Shared ⟨j,[]⟩) = some (.shared bs) := by
  have ok := readWhole localBytes p
  simp only [readArg,guard,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq,Actual.buffer.injEq] at ok
  obtain ⟨_,found,_,rfl⟩ := ok
  simp only [readArg,found,Option.bind_eq_bind,Option.bind_some]
  rfl

private def octet (n : Nat) : Option (Fin 256) :=
  if h : n < 256 then some ⟨n,h⟩ else none

private theorem bounded {xs : List Nat} (ok : ∀ n ∈ xs, n < 256) : ∃ bs, xs.mapM octet = some bs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons n xs ih =>
    obtain ⟨bs,rest⟩ := ih (fun k mem => ok k (List.mem_cons_of_mem _ mem))
    have head := ok n (List.mem_cons_self)
    exact ⟨⟨n,head⟩ :: bs,by rw [List.mapM_cons,rest]; simp [octet,head]⟩

theorem readConstant {xs : List Nat} (ok : Constant.bytes p i = some xs)
    (f : Func) (s : Store) : ∃ bs, readArg p f s (.Const i) = some (.shared bs) := by
  obtain ⟨bs,converted⟩ := bounded (Constant.limits ok).2
  refine ⟨bs,?_⟩
  change (do
    let ns ← Constant.bytes p i
    return Actual.shared (← ns.mapM octet)) = _
  rw [ok]
  simp [converted]

theorem argumentReady {a : Arg} {t : Parameter} (model : Static.Models p f st s)
    (checked : argument p f st a t = true) :
    ∃ x, readArg p f s a = some x ∧ x.param = t ∧ x.output = none := by
  unfold argument at checked
  split at checked <;> try contradiction
  · obtain ⟨z,got⟩ := RandomReady.scalarReady model checked
    exact ⟨_,got,rfl,rfl⟩
  · obtain ⟨bs,atLocal⟩ := RandomReady.whole model checked
    exact ⟨_,readSharedWhole atLocal p,rfl,rfl⟩
  · obtain ⟨xs,constant⟩ := Option.isSome_iff_exists.mp checked
    obtain ⟨bs,got⟩ := readConstant constant f s
    exact ⟨_,got,rfl,rfl⟩

theorem argumentsReady (model : Static.Models p f st s) (checked : arguments p f st args ts = true) :
    ∃ xs, args.mapM (readArg p f s) = some xs ∧ xs.map Actual.param = ts ∧
      xs.filterMap Actual.output = [] := by
  induction args generalizing ts with
  | nil => cases ts <;> first | exact ⟨[],rfl,rfl,rfl⟩ | contradiction
  | cons a rest ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨x,got,param,no⟩ := argumentReady model one
      obtain ⟨xs,tail,params,none⟩ := ih more
      exact ⟨x::xs,by simp [got,tail],by simp [param,params],by simp [no,none]⟩

theorem prepareCall (ok : check p f st (.Call (some dst) (.Fn i) args []) = true)
    (model : Static.Models p f st s) (tickets : clear s dst none = true) :
    ∃ op xs, prepare p f s (.Call (some dst) (.Fn i) args []) = some ⟨op,dst,i,xs,none,[]⟩ := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨g,decl,op,metadata,⟨⟨⟨sig,eff⟩,slot⟩,apart⟩,checked⟩ := ok
  obtain ⟨xs,read,layout,noOutput⟩ := argumentsReady model checked
  refine ⟨op,xs,?_⟩
  have selected : selectOutput xs = some (none,[]) := by simp only [selectOutput,noOutput]
  simp only [prepare,inspect,decl,metadata,sig,eff,slot,RandomReady.destination model slot,
    read,layout,selected,apart,tickets,Option.bind_eq_bind,Option.bind_some,Bool.true_and,
    guard,if_true,Option.pure_def]

theorem prepareOfCheck (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) :
    ∃ a, prepare p f s k = some a ∧ a.slot = none ∧ a.old = [] := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨op,xs,done⟩ := prepareCall ok model tickets
  exact ⟨_,done,rfl,rfl⟩

theorem progress (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true) (obs : Host.Observe Inputs) (w : Effects.World) :
    ∃ r out u, step p f k obs s w r = some (out,u) := by
  obtain ⟨_,done,_⟩ := prepareOfCheck ok model tickets
  exact HostLive.progress done obs w

/-- A typed store gives a conservative static view of the currently live
    roots. This makes no claim that a specific store is reachable. -/
def snapshot (s : Store) : Static.St := {whole := s.locals.map Full.Value.live, maybe := []}

theorem snapshotModels (ok : typed p f s = true) : Static.Models p f (snapshot s) s := by
  obtain ⟨length,types⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · exact beq_iff_eq.mp length
  · intro l v d atSlot decl
    exact Static.fitsHas (Static.zipAll.mp types l v d atSlot decl)
  · intro l v path x whole atSlot seen hole
    have live : v.live = true := by simpa [Static.St.isWhole,snapshot,atSlot] using whole
    exact absurd hole (Static.liveGet live seen)
  all_goals simp [snapshot,Static.St.may]

#print axioms prepareOfCheck
#print axioms progress
#print axioms snapshotModels
end Makoto.S1.HostLive.ScalarReady
