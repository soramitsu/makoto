import HostFlowContracts

/-! A selected body that returns the status of one host operation.
    The recovered contract includes the original arguments, effect
    charge, buffer frame, exact output store and signed result. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Head where
  dst : Nat
  callee : Nat
  actuals : List Arg
  first : Nat
  last : Nat
  atCall : Schema.Span
  atReturn : Schema.Span

def Head.kind (h : Head) : StmtKind := .Call (some h.dst) (.Fn h.callee) h.actuals []

def Head.body (h : Head) : Block :=
  [⟨h.kind,h.first,h.atCall⟩,⟨.Return (some (.Copy h.dst)),h.last,h.atReturn⟩]

def recognize (p : Schema.Program) : Block → Option Head
  | [⟨.Call (some d) (.Fn j) xs [],x,s⟩,⟨.Return (some (.Copy e)),y,t⟩] =>
    let h : Head := ⟨d,j,xs,x,y,s,t⟩
    if d = e ∧ Machine.marked p h.kind = true ∧ Ceiling.scan p 1 0 h.body = true then
      some h else none
  | _ => none

variable {p : Schema.Program} {slots : List Nat} {i : Nat} {f : Func}
  {h : Head} {code : Block} {args : List Full.Value} {input : Calls.Oracle}
  {obs : Machine.Obs} {w u : Effects.World} {b : Raw.Budget}
  {s out : Store} {a : Site} {t : Host.State} {limit : Bool} {n : Nat}

theorem parts (ok : recognize p code = some h) :
    code = h.body ∧ Machine.marked p h.kind = true ∧ Ceiling.scan p 1 0 code = true := by
  unfold recognize at ok
  split at ok
  · dsimp only at ok
    split at ok
    · rename_i cond
      obtain ⟨rfl,tag,scan⟩ := cond
      cases ok
      exact ⟨rfl,tag,scan⟩
    · contradiction
  · contradiction

def Result (p : Schema.Program) (f : Func) (h : Head) (args : List Full.Value)
    (obs : Machine.Obs) (w : Effects.World) (out : Store) (u : Effects.World) (t : Host.State) :=
  ∃ s a, Calls.prepare p f args = some s ∧ prepare p f s h.kind = some a ∧
    a.dst = h.dst ∧ a.callee = h.callee ∧ Post obs a s w out u ∧
    HostLive.Safe p f a s w out u t ∧ ∃ r, Host.Admitted obs a.call a.initial r ∧
      t = Host.applyReply a.call a.initial r ∧ out = write s a.dst a.slot t

def contract (h : Head) (args : List Full.Value) (obs : Machine.Obs) (w : Effects.World) :
    Contract := fun p f c m u v =>
  c.ticks = 2 ∧ ∃ t, Result p f h args obs w m.live.store u t ∧ v = number t.status .I64

private def initialAt (h : Head) (i : Nat) : Raw.Config Window :=
  ⟨Raw.start machine i h.body,[],0⟩

private def rest (h : Head) (i : Nat) :=
  Machine.after (initialAt h i) ⟨h.body,1⟩ []

private def phase (i : Nat) (p : Schema.Program) (f : Func) (h : Head) (args : List Full.Value)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World) (b : Raw.Budget) :
    Continue Window := fun c m u =>
  (c = initialAt h i ∧ u = w ∧ ∃ s, Calls.prepare p f args = some s ∧
    m = Calls.boot f i s b input) ∨
  (c = rest h i ∧ ∃ out t, Result p f h args obs w out u t ∧ m = Calls.boot f i out b input)

private theorem readBack (result : Result p f h args obs w out u t) :
    Full.readOperand out (.Copy h.dst) = some (number t.status .I64,out) := by
  obtain ⟨s,a,_,_,eq,_,_,done,_⟩ := result
  rw [← eq]
  simp [Full.readOperand,Full.load,Full.locate,Full.resolve,Full.get,done.store.status,
    done.store.statusLive,Full.numberFree,guard]

private theorem returnStatus (idx : p.fns[i]? = some f)
    (result : Result p f h args obs w out u t) (b : Raw.Budget) (input : Calls.Oracle) :
    Calls.perform p (Calls.boot f i out b input) (.Return (some (.Copy h.dst))) =
      .ok {data := Calls.boot f i out b input,result := some (number t.status .I64)} := by
  simp only [Calls.perform,Calls.boot,bindOk,mustOk,reqOk,readBack result]
  exact ⟨f,idx,(),rfl,_,rfl,rfl⟩

private theorem ready (selected : selection p slots = true)
    (inv : Inv slots.contains ⟨f,args⟩ p b (initialAt h i) (Calls.boot f i s b input))
    (tag : Machine.marked p h.kind = true)
    (fresh : spent machine b (initialAt h i) = false) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (Calls.boot f i s b input) h.kind = some (g,a) := by
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  cases pass : Machine.check p (Calls.boot f i s b input) h.kind with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    have failed : effectAt machine (Machine.engine obs) p f
        ⟨Calls.boot f i s b input,w,rs⟩ (initialAt h i).live.stack = .error .invalid := by
      change Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ h.kind = _
      simp only [Machine.perform,tag,if_true,pass]
    rw [failed] at progress
    simp [Checked,Static.Named] at progress

private theorem stepCall (selected : selection p slots = true)
    (idx : p.fns[i]? = some f) (tag : Machine.marked p h.kind = true)
    (inv : Inv slots.contains ⟨f,args⟩ p b (initialAt h i) (Calls.boot f i s b input))
    (prep : Calls.prepare p f args = some s)
    (fresh : spent machine b (initialAt h i) = false) (rs : Machine.Tape obs) :
    localGoal p b (contract h args obs w p f) (phase i p f h args input obs w b) (initialAt h i)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (initialAt h i).live.stack) := by
  obtain ⟨g,a,pass⟩ := ready selected inv tag fresh w rs
  obtain ⟨atSlot,preparedAt,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at atSlot
  rw [idx] at atSlot
  cases atSlot
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep preparedAt).mp ⟨_,done⟩
  have accepted := (completed preparedAt).mp done
  have accurate := HostLive.safe preparedAt done
  have ran : effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
      (initialAt h i).live.stack =
      .ok {data := ⟨Machine.put (Calls.boot f i s b input) out,u,Machine.tail rs⟩} :=
    Machine.host pass done
  have time : (initialAt h i).ticks < b.steps := by
    change decide (b.steps ≤ (initialAt h i).ticks) = false at fresh
    exact Nat.lt_of_not_le (of_decide_eq_false fresh)
  have next : Raw.step machine p b {} (initialAt h i) = ⟨.next,.running,rest h i⟩ :=
    Machine.hostControl (x := ⟨h.body,0⟩) (i := h.first) (sp := h.atCall) rfl rfl pass time
  rw [ran]
  simp only [localGoal,next]
  refine Or.inr ⟨rfl,out,_,⟨s,a,prep,preparedAt,?_,?_,complete,accurate,_,accepted.1,rfl,accepted.2.1⟩,rfl⟩
  all_goals
    obtain ⟨_,_,eq,_⟩ := Machine.called pass
    simp only [Head.kind,StmtKind.Call.injEq,Callee.Fn.injEq,Option.some.injEq] at eq
    first | exact eq.1.symm | exact eq.2.1.symm

private theorem stepReturn (idx : p.fns[i]? = some f)
    (result : Result p f h args obs w out u t)
    (fresh : spent machine b (rest h i) = false) (input : Calls.Oracle) (rs : Machine.Tape obs) :
    localGoal p b (contract h args obs w p f) (phase i p f h args input obs w b) (rest h i)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i out b input,u,rs⟩
        (rest h i).live.stack) := by
  have ran : effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i out b input,u,rs⟩
      (rest h i).live.stack =
      .ok {data := ⟨Calls.boot f i out b input,u,rs⟩,result := some (number t.status .I64)} := by
    change Machine.ordinary _ (Calls.perform p (Calls.boot f i out b input)
      (.Return (some (.Copy h.dst)))) = _
    rw [returnStatus idx result]
    rfl
  rw [ran]
  refine ⟨?_,t,result,rfl⟩
  change decide (b.steps ≤ 1) = false at fresh
  have enough : ¬ 2 > b.steps := by have := of_decide_eq_false fresh; omega
  simp [rest,initialAt,Machine.after,Raw.start,Raw.step,Raw.dispatch,Raw.fetch,
    machine,Raw.advance,Head.body,Raw.locking,enough,Raw.plan,Raw.act]

theorem checks (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (tag : Machine.marked p h.kind = true) :
    Checks slots p i f h.body args input obs w b limit 2 (contract h args obs w) := by
  refine ⟨phase i p f h args input obs w b,fun s prep => Or.inl ⟨rfl,rfl,s,prep,rfl⟩,?_,?_⟩
  · rintro _ _ _ _ _ (⟨rfl,_⟩ | ⟨rfl,_⟩) <;> simp [rest,initialAt,Machine.after]
  · rintro _ _ _ inv (⟨rfl,rfl,s,prep,rfl⟩ | ⟨rfl,out,t,result,rfl⟩) fresh rs
    · exact stepCall selected idx tag inv prep fresh rs
    · exact stepReturn idx result fresh input rs

theorem satisfiesFromBytes {bs : List UInt8} (read : decodeAll bs = some p)
    (selected : selection p slots = true) (inside : i ∈ slots)
    (idx : p.fns[i]? = some f) (body : f.body = some code) (ok : recognize p code = some h)
    (typed : Static.Admissible p f args) (depth : 0 < b.depth)
    (time : limit = false → 2 ≤ b.steps ∧ 24 ≤ n) :
    (∀ q, Represents bs q ↔ q = p) ∧
    satisfies p i args input obs w b n limit (contract h args obs w) := by
  obtain ⟨rfl,tag,scan⟩ := parts ok
  refine ⟨uniqueAt read,functionIff.mp
    (condition selected inside idx body typed depth (checks selected idx tag) ?_)⟩
  intro total
  exact ⟨⟨1,larger (Nat.zero_le _) scan⟩,time total⟩

theorem consequence {post next : Contract} (idx : p.fns[i]? = some f)
    (established : satisfies p i args input obs w b n limit post)
    (change : ∀ c m u v, post p f c m u v → next p f c m u v) :
    satisfies p i args input obs w b n limit next := by
  obtain ⟨depth,g,c,s,decl,start,prep,runs⟩ := established
  rw [idx] at decl
  cases decl
  refine ⟨depth,f,c,s,idx,start,prep,fun tape => ?_⟩
  specialize runs tape
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · exact ⟨runs.1,change _ _ _ _ runs.2⟩

#print axioms checks
#print axioms satisfiesFromBytes
end Makoto.S1.HostLive.StaticFlow.Wrapper
