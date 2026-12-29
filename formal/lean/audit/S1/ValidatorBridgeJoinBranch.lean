import ValidatorBridgeJoinEntry

/-! The first statement is an If. Run the operand check before either
    arm, then check the shared suffix at the validator's joined state.
    Neither the branch taken nor the store at the join is an input to
    the safety theorem. -/
namespace Makoto.S1.ValidatorBridge.Flow.Entry
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

def trace (p : Schema.Program) (f : Func) (cond : Operand) (yes no : Block) :
    Option (Static.Out × Static.Out) := do
  let (ty,u) ← Static.operand p f (Static.begin f) cond
  guard (ty = .Bool)
  let a ← Static.block p f yes u
  let b ← Static.block p f no u
  return (a,b)

def accepts (p : Schema.Program) (f : Func) : Bool :=
  f.locals.all (Static.boundSlot p) && Static.bounded p 64 f.ret &&
  match f.body with
  | some (⟨.If cond yes no,_,_⟩ :: rest) =>
    match trace p f cond yes no with
    | some (a,b) => after p f a b rest
    | none => false
  | _ => false

variable {p : Schema.Program} {f : Func} {fid n : Nat} {args : List Value}
variable {s r : Store} {c d : Config Window} {b : Budget} {why : Fault}

private theorem declarations (ok : accepts p f = true) : Static.Closed p f := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨fun _ _ slot => ok.1.1 _ (List.mem_of_getElem? slot),ok.1.2⟩

theorem first (ok : accepts p f = true) (begins : Begins p fid args b f c s)
    (room : spent machine b c = false) :
    Static.Safe (effectAt machine engine p f s c.live.stack) (Static.Ends p f b c) := by
  have closed := declarations ok
  obtain ⟨_,index,start',_,init'⟩ := begins
  have model := initial init'
  simp only [accepts,Bool.and_eq_true] at ok
  have body := ok.2
  split at body
  · rename_i cond yes no site span rest decl
    split at body
    · rename_i left right tested
      simp only [trace,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
        Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at tested
      obtain ⟨_,u,read,_,rfl,a,one,h,two,rfl,rfl⟩ := tested
      let x : Stmt := ⟨.If cond yes no,site,span⟩
      let w := machine.start (x::rest)
      let next : Window := ⟨x::rest,1⟩
      have begin' : beginAt machine p fid = some ⟨start machine fid (x::rest),[],0⟩ := by
        simp [beginAt,index,decl,x]
      rw [begin'] at start'
      have state := (Option.some.inj start').symm
      have top : c.live.stack = [.block w] := by rw [state]; rfl
      have alone : c.saved = [] := by rw [state]
      have found : machine.fetch w = some (x,next) := rfl
      have time : c.ticks < b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      obtain ⟨q,t,eff,m⟩ := Static.branchOk model read
      simp only [effectAt,top,found]
      change Static.Safe (perform f s (.If cond yes no)) _
      simp only [perform,eff]
      refine Static.continues closed alone
        (k' := [.block (machine.start (if q then yes else no)),.block next])
        (n := c.ticks+1) (w := false) ?_ rfl m (.self ?_)
      · rw [Static.fetched' top found time rfl]; exact ⟨rfl,rfl⟩
      · cases q
        · exact arm (w := next) body (.inr rfl) two
        · exact arm (w := next) body (.inl rfl) one
    contradiction
  contradiction

theorem progress (ok : accepts p f = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b n c s d r) (room : spent machine b d = false) :
    Static.Safe (effectAt machine engine p f r d.live.stack) (Static.Ends p f b d) := by
  cases path with
  | here => exact first ok begins room
  | more go later =>
    have next := first ok begins (unspent (.inl go.2.2.1))
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · have closed := declarations ok
      exact Static.advance closed (Static.remains closed inv later) room
    rw [go.2.2.1] at done
    contradiction

theorem faults (ok : accepts p f = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b n c s d r) (bad : Fails machine engine p f b d r why) :
    (why = .limit ∧ spent machine b d = true) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  cases room : spent machine b d with
  | true => exact .inl ⟨by simpa [Fails,room,engine] using bad,rfl⟩
  | false =>
    refine .inr (Static.named.mp ?_)
    have next := progress ok begins path room
    cases eq : effectAt machine engine p f r d.live.stack with
    | error e =>
      rw [eq] at next
      simp only [Fails,room,eq,Bool.false_eq_true,if_false] at bad
      subst bad; exact next
    | ok a =>
      rw [eq] at next
      obtain ⟨shape,next⟩ := next
      have shape : engine.shape p f a.data = true := shape
      rcases next with ⟨go,none,_⟩ | ⟨done,v,some,ends⟩
      · simp [Fails,room,eq,shape,go,none] at bad
      · have ends : engine.finish p f a.data v = true := ends
        simp [Fails,room,eq,shape,done,some,ends] at bad

/-- The executable argument initializer is the only store premise.
    The body and the two initial configurations follow from acceptance. -/
theorem outcome (ok : accepts p f = true) (index : p.fns[fid]? = some f)
    (ready : init p f args = some s) :
    (∃ out, enter p fid args b n = .success out) ∨
    ∃ why i ticks, enter p fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  cases result : enter p fid args b n with
  | success out => exact .inl ⟨out,rfl⟩
  | rejected why i ticks =>
    refine .inr ⟨why,i,ticks,rfl,?_⟩
    rcases Nat.eq_zero_or_pos b.depth with zero | depth
    · simp [enter,zero] at result
      simp [← result.1]
    cases body : f.body with
    | none => simp [accepts,body] at ok
    | some code =>
      have start' : beginAt machine p fid = some ⟨start machine fid code,[],0⟩ := by
        simp [beginAt,index,body]
      have begins : Begins p fid args b f ⟨start machine fid code,[],0⟩ s :=
        ⟨depth,index,start',by rw [← Raw.initial machine,start']; rfl,ready⟩
      obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins result
      rcases stops.2 with ⟨_,eq,_⟩ | ⟨_,_,bad⟩
      · simp [eq,engine]
      · rcases faults ok begins path bad with ⟨rfl,_⟩ | known
        · simp
        · exact List.mem_append_left [Fault.limit] known

#print axioms outcome
#print axioms first
#print axioms progress
#print axioms faults
end Makoto.S1.ValidatorBridge.Flow.Entry
