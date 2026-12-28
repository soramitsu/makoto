import HostStep
import GateLoop

/-! Replay the random call of gate::main::draw on actual Core locals and
    compare it with GateLoop. This projection models the host calls and
    their exit test. It leaves the other temporaries alone. -/
namespace Makoto.S1.GateLive
open HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The kind at site 2 of main::draw. -/
def kind : Schema.StmtKind :=
  .Call (some 1) (.Fn 9) [.Mut ⟨0,[]⟩,.Value (.Const (.Int "1" .Usize))] []

def site (bs : Host.Bytes) : HostLive.Site :=
  ⟨.Random,1,9,[.buffer 0 bs,.scalar .Usize 1],some 0,bs⟩

/-- Random has no deterministic observation arguments. -/
def inputs : HostLive.Inputs := []

inductive Stop where
  | waiting
  | returned (x : Int) (unused : List Host.Reply)

/-- Obtain the two values from the updated store itself, requiring an
    actual I64 local and a singleton array of U8. -/
def values (s : Raw.Full.Store) : Option (Int × Int) := do
  let .node (.number status .I64) [] ← s.locals[1]? | none
  let .node .array [.node (.number x .U8) []] ← s.locals[0]? | none
  return (status,x)

def run (p : Schema.Program) (f : Schema.Func) (obs : Host.Observe Inputs)
    (s : Raw.Full.Store) (w : Effects.World) :
    List Host.Reply → Option (Raw.Full.Store × Effects.World × Stop)
  | [] => some (s,w,.waiting)
  | r::rs => do
    let (out,u) ← step p f kind obs s w r
    let (status,x) ← values out
    if status == 0 && x != 0 then return (out,u,.returned x rs)
    else run p f obs out u rs

def stop : GateLoop.Outcome → Stop
  | .waiting _ => .waiting
  | .returned x _ tail => .returned x tail

def state : GateLoop.Outcome → Host.State
  | .waiting t | .returned _ t _ => t

def unused : GateLoop.Outcome → List Host.Reply
  | .waiting _ => []
  | .returned _ _ tail => tail

def charge (w : Effects.World) (n : Nat) : Effects.World :=
  {w with history := w.history ++ List.replicate n .rand}

variable {p : Schema.Program} {f : Schema.Func} {obs : Host.Observe Inputs}
  {s out : Raw.Full.Store} {w u : Effects.World} {a t : Host.State}
  {r : Host.Reply} {rs : List Host.Reply}

theorem request (bs : Host.Bytes) :
    (site bs).call = GateRandom.request 1 inputs := by rfl

/-- The signed status stored from the preceding call is not part of the
    next random request. The initial bytes are the entire current array. -/
theorem admitted :
    Host.Admitted obs (site a.buf).call (site a.buf).initial r ↔
      Host.Admitted obs (GateRandom.request 1 inputs) a r := by rfl

theorem nextState (a : Host.State) (r : Host.Reply) :
    Host.applyReply (site a.buf).call (site a.buf).initial r =
      GateLoop.advance inputs a r := by rfl

private theorem guarded {P : Prop} [Decidable P] {u : Unit} :
    (guard P : Option Unit) = some u ↔ P := by
  cases u
  by_cases h : P <;> simp [guard,h]

/-- Keep the program, declaration and call shape fixed. Re-read the
    actual bytes and recheck the status slot following every update. -/
theorem preparedAgain (ok : prepare p f s kind = some (site a.buf))
    (wrote : Written s 1 (some 0) a.buf t out) :
    prepare p f out kind = some (site t.buf) := by
  have ready := prepared ok
  have whole := readWhole (bufferAfter ready wrote (j := 0) rfl) p
  obtain ⟨g,index,sig,fx⟩ := ready.signature
  obtain ⟨args,stmt,_,indep⟩ := ready.arguments
  cases stmt
  simp only [prepare,kind,inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Bool.and_eq_true]
  refine ⟨g,index,.Random,HostDispatch.acceptsMetadata sig,(),sig,(),?_,(),
    ⟨ready.destination,availableAfter wrote⟩,(site t.buf).actuals,?_,(),by rfl,
    some 0,t.buf,rfl,(),⟨indep,?_⟩,rfl⟩
  · simpa [List.all_eq_true] using fx
  · have literal : readArg p f out (.Value (.Const (.Int "1" .Usize))) = some (.scalar .Usize 1) := by cbv
    simp [List.mapM_cons,whole,literal,site]
  · have saved := ready.tickets
    change clear out 1 (some 0) = true
    unfold clear
    rw [wrote.tickets]
    exact saved

theorem readBack (one : GateLoop.One t) (wrote : Written s 1 (some 0) a.buf t out) :
    values out = some (t.status,GateLoop.byte t.buf) := by
  have len : t.buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp len
  simp only [values,wrote.status,wrote.buffer 0 rfl,h]
  rfl

/-- Data and resource accounting between any two iterations. -/
structure Preserved (p : Schema.Program) (f : Schema.Func) (s out : Raw.Full.Store) : Prop where
  typed : Raw.Full.typed p f s = true → Raw.Full.typed p f out = true
  others : ∀ i, 2 ≤ i → out.locals[i]? = s.locals[i]?
  length : out.locals.length = s.locals.length
  tickets : out.tickets = s.tickets
  retired : out.retired = s.retired
  owners : out.ids = s.ids
  inventory : out.inventory = s.inventory

theorem Preserved.refl : Preserved p f s s := ⟨id,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Preserved.trans {mid : Raw.Full.Store} (first : Preserved p f s mid)
    (last : Preserved p f mid out) : Preserved p f s out :=
  ⟨last.typed ∘ first.typed,fun i far => (last.others i far).trans (first.others i far),
    last.length.trans first.length,last.tickets.trans first.tickets,last.retired.trans first.retired,
    last.owners.trans first.owners,last.inventory.trans first.inventory⟩

/-- A single admitted reply always takes one checked host step, reads
    the same status and byte as the abstract loop and pays one effect. -/
theorem round (ok : prepare p f s kind = some (site a.buf)) (one : GateLoop.One a)
    (allowed : Host.Admitted obs (GateRandom.request 1 inputs) a r) (w : Effects.World) :
    let t := GateLoop.advance inputs a r
    let out := write s 1 (some 0) t
    step p f kind obs s w r = some (out,Host.charge .random w) ∧
    Preserved p f s out ∧ prepare p f out kind = some (site t.buf) ∧
    GateLoop.One t ∧ out.locals[1]? = some (Raw.Full.number t.status .I64) ∧
    values out = some (t.status,GateLoop.byte t.buf) := by
  let t := GateLoop.advance inputs a r
  let out := write s 1 (some 0) t
  have ran : step p f kind obs s w r = some (out,Host.charge .random w) :=
    (completed ok).mpr ⟨admitted.mpr allowed,rfl,rfl⟩
  have valid := safe ok ran
  have wrote : Written s 1 (some 0) a.buf t out := valid.store
  have wide : GateLoop.One t := GateRandom.drawLength allowed one
  exact ⟨ran,⟨valid.typed,fun i far => wrote.other i (by omega) (fun eq => by cases eq; omega),
    wrote.length,wrote.tickets,wrote.retired,wrote.owners,wrote.inventory⟩,preparedAgain ok wrote,wide,
    wrote.status,readBack wide wrote⟩

theorem unfoldRun (ran : step p f kind obs s w r = some (out,u))
    (seen : values out = some (t.status,GateLoop.byte t.buf)) :
    run p f obs s w (r::rs) = if GateLoop.accepts t then
      some (out,u,.returned (GateLoop.byte t.buf) rs) else run p f obs out u rs := by
  simp only [run,ran,seen,Option.bind_eq_bind,Option.bind_some,Option.pure_def,GateLoop.accepts]
  split <;> rfl

/-- Both machines stop at exactly the same reply. Only the consumed
    prefix contributes to the world history. -/
structure Aligned (p : Schema.Program) (f : Schema.Func) (s : Raw.Full.Store)
    (w : Effects.World) (rs : List Host.Reply) (out : Raw.Full.Store)
    (u : Effects.World) (result : GateLoop.Outcome) : Prop where
  frame : Preserved p f s out
  prepared : prepare p f out kind = some (site (state result).buf)
  one : GateLoop.One (state result)
  idle : rs = [] → out = s
  status : rs ≠ [] → out.locals[1]? = some (Raw.Full.number (state result).status .I64)
  suffix : (unused result).length ≤ rs.length
  charged : u = charge w (rs.length - (unused result).length)

private theorem pay (w : Effects.World) (n : Nat) :
    charge (Host.charge .random w) n = charge w (n+1) := by
  simp [charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind,List.replicate_succ]

theorem simulate (ok : prepare p f s kind = some (site a.buf)) (one : GateLoop.One a)
    (allowed : GateLoop.admitted obs inputs a rs) (w : Effects.World) :
    let result := GateLoop.run inputs a rs
    ∃ out u, run p f obs s w rs = some (out,u,stop result) ∧ Aligned p f s w rs out u result := by
  induction rs generalizing a s w with
  | nil =>
    refine ⟨s,w,rfl,.refl,ok,one,fun _ => rfl,fun bad => absurd rfl bad,Nat.le_refl _,?_⟩
    simp [GateLoop.run,unused,charge]
  | cons r rs ih =>
    obtain ⟨first,more⟩ := allowed
    obtain ⟨ran,frame,next,wide,status,seen⟩ := round ok one first w
    dsimp only
    rw [unfoldRun ran seen,GateLoop.run]
    cases test : GateLoop.accepts (GateLoop.advance inputs a r) with
    | true =>
      simp only [if_true]
      refine ⟨_,_,rfl,frame,next,wide,by simp,fun _ => status,Nat.le_succ _,?_⟩
      simp [unused,charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind]
    | false =>
      simp only [Bool.false_eq_true,if_false]
      obtain ⟨out,u,later,fine⟩ := ih next wide (more test) (Host.charge .random w)
      refine ⟨out,u,later,frame.trans fine.frame,fine.prepared,fine.one,by simp,?_,
        Nat.le_succ_of_le fine.suffix,?_⟩
      · intro _
        by_cases empty : rs = []
        · rw [fine.idle empty,empty]
          exact status
        · exact fine.status empty
      · rw [fine.charged,pay,List.length_cons]
        have := fine.suffix
        congr 1
        omega

variable {result : GateLoop.Outcome}

/-- Even with no new replies the buffer is available. After any call
    the status is available too, including a final negative error. -/
theorem Aligned.buffer (ok : Aligned p f s w rs out u result) :
    out.locals[0]? = some (encode (state result).buf) :=
  ((HostLive.prepared ok.prepared).source 0 rfl).1

theorem Aligned.observed (ok : Aligned p f s w rs out u result) (nonempty : rs ≠ []) :
    values out = some ((state result).status,GateLoop.byte (state result).buf) := by
  have one := ok.one
  have len : (state result).buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp len
  simp only [values,ok.status nonempty,ok.buffer,h]
  rfl

/-- Failure to admit a consumed reply is exactly the case in which
    the live simulation refuses a prepared call sequence. -/
theorem accepted (ok : prepare p f s kind = some (site a.buf)) (one : GateLoop.One a)
    (obs : Host.Observe Inputs) (w : Effects.World) (rs : List Host.Reply) :
    (run p f obs s w rs).isSome = true ↔ GateLoop.admitted obs inputs a rs := by
  refine ⟨fun ran => ?_,fun allowed => ?_⟩
  · induction rs generalizing a s w with
    | nil => trivial
    | cons r rs ih =>
      cases effect : step p f kind obs s w r with
      | none => simp [run,effect] at ran
      | some pair =>
        obtain ⟨out,u⟩ := pair
        have allowed := (admitted (a := a)).mp ((completed ok).mp effect).1
        have wrote : Written s 1 (some 0) a.buf (GateLoop.advance inputs a r) out :=
          (safe ok effect).store
        have wide : GateLoop.One (GateLoop.advance inputs a r) := GateRandom.drawLength allowed one
        refine ⟨allowed,fun again => ih (preparedAgain ok wrote) wide u ?_⟩
        rw [unfoldRun effect (readBack wide wrote),again,if_neg (by decide)] at ran
        exact ran
  · obtain ⟨_,_,ran,_⟩ := simulate ok one allowed w
    rw [ran]; rfl

/-- The entry requires precisely the preparation of site 2 on the
    initial store. Its declaration, permissions and slot checks are run
    again at every subsequent iteration of the same program. -/
theorem draw (ok : prepare p f s kind = some (site [0]))
    (allowed : GateLoop.admitted obs inputs GateLoop.initial rs) (w : Effects.World) :
    let result := GateLoop.run inputs GateLoop.initial rs
    GateLoop.Progress obs inputs GateLoop.initial rs result ∧
      ∃ out u, run p f obs s w rs = some (out,u,stop result) ∧ Aligned p f s w rs out u result :=
  ⟨GateLoop.draw allowed,simulate (a := GateLoop.initial) ok (by rfl) allowed w⟩

/-- For every n the actual store can make n calls, pay for n random
    effects and still be waiting for its first nonzero success. -/
theorem zeros (ok : prepare p f s kind = some (site [0]))
    (obs : Host.Observe Inputs) (w : Effects.World) (n : Nat) :
    ∃ out, run p f obs s w (List.replicate n GateLoop.zeroReply) = some (out,charge w n,.waiting) ∧
      Preserved p f s out ∧ prepare p f out kind = some (site [0]) := by
  obtain ⟨allowed,end'⟩ := GateLoop.zeros obs inputs n
  obtain ⟨out,u,ran,aligned⟩ := (draw ok allowed w).2
  rw [end'] at ran aligned
  have pay := aligned.charged
  simp only [unused,List.length_replicate,List.length_nil,Nat.sub_zero] at pay
  rw [pay] at ran
  exact ⟨out,ran,aligned.frame,aligned.prepared⟩

/-- A successful draw following n retries stops before looking at any
    suffix, even if the next proposed reply would be invalid. -/
theorem zeroThenSuccess (ok : prepare p f s kind = some (site [0]))
    (obs : Host.Observe Inputs) (w : Effects.World) (n : Nat) (tail : List Host.Reply) :
    ∃ out, run p f obs s w (List.replicate n GateLoop.zeroReply ++ ⟨0,[255]⟩::tail) =
      some (out,charge w (n+1),.returned 255 tail) ∧
      Preserved p f s out ∧ values out = some (0,255) := by
  obtain ⟨allowed,end'⟩ := GateLoop.zeroThenSuccess obs inputs n tail
  obtain ⟨out,u,ran,aligned⟩ := (draw ok allowed w).2
  rw [end'] at ran aligned
  have pay := aligned.charged
  simp only [unused,List.length_replicate,List.length_append,List.length_cons] at pay
  rw [pay,show n + (tail.length + 1) - tail.length = n+1 by omega] at ran
  exact ⟨out,ran,aligned.frame,aligned.observed (by simp)⟩

#print axioms preparedAgain
#print axioms round
#print axioms simulate
#print axioms accepted
#print axioms draw
#print axioms zeros
#print axioms zeroThenSuccess
end Makoto.S1.GateLive
