import EchoPoolTail

/-! The finite service exits the accept loop, closes its listener and
    compares the real completed count with slot 22. Keep the late local
    capacity and the availability of slot 44 explicit. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Listener
open Schema Raw Full Goal EchoParent
open EchoReceive (put putOther Trace copy numberLive bitLive numberFree)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def args : List Schema.Arg := [.Value (.Copy 5)]
def close : StmtKind := .Call (some 44) (.Fn 28) args []
def save : StmtKind := .Let 45 (.Use (.Copy 44))
def net (listener : Int) : HostLive.Site := ⟨.NetClose,44,28,[.scalar .I64 listener],none,[]⟩
def ret : StmtKind := .Return (some (.Const (.Int "0" .U8)))
def suffix (loop : StmtKind) : List (Nat × StmtKind) :=
  [(65,close),(66,save),(67,loop),(74,.Drop ⟨17,[]⟩),(75,.Drop ⟨12,[]⟩),(76,ret)]

def layout (p : Schema.Program) (f : Func) :=
  EchoParent.signature p f 28 .NetClose && EchoReceive.localType f 5 (.Int .I64) &&
    resultSlot f 44 && HostLive.independent f args 44 none

def closingSyntax : Block → Bool
  | [⟨.Call (some 44) (.Fn 28) [.Value (.Copy 5)] [],65,_⟩,
     ⟨.Let 45 (.Use (.Copy 44)),66,_⟩,⟨_,67,_⟩,
     ⟨.Drop ⟨17,[]⟩,74,_⟩,⟨.Drop ⟨12,[]⟩,75,_⟩,
     ⟨.Return (some (.Const (.Int "0" .U8))),76,_⟩] => true
  | _ => false

def accepts (p : Schema.Program) (f : Func) :=
  layout p f && f.body.any fun body => closingSyntax (body.drop 22)

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s : Store}
  {listener cap : Int} {obs : Machine.Obs}

theorem shape (ok : accepts p f = true) :
    ∃ b t, f.body = some b ∧ kinds (b.drop 22) = suffix t := by
  obtain ⟨b,body,h⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  refine ⟨b,?_⟩
  generalize eq : b.drop 22 = code at h ⊢
  unfold closingSyntax at h
  split at h <;> first | contradiction | exact ⟨_,body,rfl⟩

theorem ready (ok : layout p f = true)
    (fd : s.locals[5]? = some (number listener .I64)) (bound : Data.inRange .I64 listener = true)
    (avail : available s 44 = true) (checks : s.tickets = []) :
    prepare p f s close = some (net listener) := by
  simp only [layout,EchoParent.signature,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨g,found,⟨op,sig⟩,effects⟩,ty⟩,dst⟩,apart⟩ := ok
  have values : args.mapM (readArg p f s) = some (net listener).actuals := by
    simp only [args,List.mapM_cons,EchoReceive.readWord ty fd bound p,List.mapM_nil]
    rfl
  have types : (net listener).actuals.map Actual.param = HostSignatures.params .NetClose := rfl
  have out : selectOutput (net listener).actuals = some (none,[]) := rfl
  simp at effects
  simp [prepare,inspect,close,found,op,sig,dst,avail,values,types,out,apart,HostLive.clear,checks,guard]
  rw [if_pos effects]
  rfl

def stopped (s : Store) :=
  put (put (put s 23 (bit true)) 25 (bit true)) 24 (bit true)

theorem breakLoop (who : Caller p f m) (h : Poll s listener cap 1 cap) (ne : cap ≠ 0)
    (z : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    Trace p (testPath z cap cap) (EchoParent.action m s w rs) (EchoParent.action m (stopped s) w rs) ∧
    Poll (stopped s) listener cap 1 cap := by
  let t := put s 23 (bit true)
  let u := put t 25 (bit true)
  have ht : Clean t := h.toClean.write _ (EchoReceive.bitFree _)
  have hu : Clean u := ht.write _ (EchoReceive.bitFree _)
  have yes : compute s (testZero .Ne) = .ok (bit true,s) := by
    simpa [ne] using zeroTest h.limit false
  have ge : compute t (.Binary .Ge (.Copy 22) (.Copy 3)) = .ok (bit true,t) := by
    simpa using geTest (s := t) ((putOther (by decide : 23 ≠ 3)).trans h.limit)
      ((putOther (by decide : 23 ≠ 22)).trans h.count)
  have flag : t.locals[23]? = some (bit true) := h.toClean.atSlot (by decide) _
  have copyFrom : u.locals[25]? = some (bit true) := ht.atSlot (by decide) _
  have test : (stopped s).locals[24]? = some (bit true) := hu.atSlot (by decide) _
  refine ⟨?_,h.unchanged (hu.write _ (EchoReceive.bitFree _)) ?_⟩
  · simp only [testPath,if_neg ne,stops,decide_eq_true ne,decide_eq_true (Int.le_refl cap),if_true]
    exact .step (bindStep who h.toClean (by decide) yes (bitLive _))
      (.step (branchStep who flag _ _) (.step (bindStep who ht (by decide) ge (bitLive _))
        (.step (useStep who hu (by decide : 24 ≤ 30) copyFrom (bitLive _))
          (.step (branchStep who test _ _) (.step (skip who false) (.done _))))))
  · intro i small
    exact (putOther (by omega : 24 ≠ i)).trans ((putOther (by omega : 25 ≠ i)).trans
      (putOther (by omega : 23 ≠ i)))

def saved (s : Store) (code : Int) :=
  put (put (stopped s) 44 (number code .I64)) 45 (number code .I64)

def Late (s : Store) := 47 < s.locals.length ∧ available s 44 = true

private theorem kept (who : Caller p f m) (h : Clean s) (size : 45 < s.locals.length)
    {x : Int} (here : s.locals[44]? = some (number x .I64))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p (EchoParent.action m s w rs) save =
      .ok {data := EchoParent.action m (put s 45 (number x .I64)) w rs} := by
  have eval : compute s (.Use (.Copy 44)) = .ok (number x .I64,s) := by
    rw [compute,copy here (numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have writable : EchoCounter.writable s 45 :=
    ⟨_,List.getElem?_eq_getElem size,h.owners _ _ (List.getElem?_eq_getElem size)⟩
  have set : Full.assign s ⟨45,[]⟩ (number x .I64) = some (put s 45 (number x .I64)) :=
    (EchoCounter.installed writable (numberLive ..)).1
  have ran : Full.perform f s save = .ok {data := put s 45 (number x .I64)} := by
    rw [save,Full.perform,eval]
    change (do return {data := ← must (Full.assign s ⟨45,[]⟩ (number x .I64))} : X Change) = _
    rw [set]
    rfl
  unfold save at ran ⊢
  simp only [EchoParent.action,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,Calls.perform,
    who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

def Checked (p : Schema.Program) (f : Func) (m : Calls.State) (s : Store) (listener cap : Int)
    (z : Spans) (w : Effects.World) (rs : Machine.Tape obs) (out : Store) :=
  let site := net listener
  let code := status rs site
  let next := put (stopped s) 44 (number code .I64)
  let charged := Host.charge site.call.op w
  let rest := Machine.tail rs
  Trace p (testPath z cap cap) (EchoParent.action m s w rs) (EchoParent.action m (stopped s) w rs) ∧
    prepare p f (stopped s) close = some site ∧
    Machine.perform p (EchoParent.action m (stopped s) w rs) close =
      .ok {data := EchoParent.action m next charged rest} ∧
    Machine.perform p (EchoParent.action m next charged rest) save =
      .ok {data := EchoParent.action m out charged rest} ∧
    out.locals[45]? = some (number code .I64) ∧
    EchoCounter.decision f out cap = .ok true ∧
    Full.perform f out ret = .ok {data := out,result := some (number 0 .U8)}

theorem shutdown (who : Caller p f m) (ok : accepts p f = true)
    (h : Poll s listener cap 1 cap) (ne : cap ≠ 0) (late : Late s)
    (z : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    Checked p f m s listener cap z w rs (saved s (status rs (net listener))) := by
  obtain ⟨trace,poll⟩ := breakLoop who h ne z w rs
  obtain ⟨size,openSlot⟩ := late
  have avail : available (stopped s) 44 = true := by
    simpa [stopped,available,put] using openSlot
  have prep := ready (Bool.and_eq_true_iff.mp ok).1 poll.listener poll.signed avail poll.tickets
  let code := status rs (net listener)
  let next := put (stopped s) 44 (number code .I64)
  let last := saved s code
  have enough : 45 < next.locals.length := by simp [next,stopped,put]; omega
  have here : next.locals[44]? = some (number code .I64) := by
    simp [next,stopped,put,show 44 < s.locals.length by omega]
  have clean : Clean next := poll.toClean.write _ (EchoReceive.numberFree ..)
  have ends : Clean last := clean.write 45 (EchoReceive.numberFree ..)
  have load (i : Nat) (le : i ≤ 47) : EchoCounter.writable last i := by
    have lt : i < last.locals.length := by simp [last,saved,stopped,put]; omega
    exact ⟨_,List.getElem?_eq_getElem lt,ends.owners _ _ (List.getElem?_eq_getElem lt)⟩
  have count : last.locals[22]? = some (EchoCounter.word cap) :=
    (putOther (by decide : 45 ≠ 22)).trans ((putOther (by decide : 44 ≠ 22)).trans poll.count)
  refine ⟨trace,prep,hostStep who prep rfl poll.tickets w rs,
    kept who clean enough here _ _,?_,?_,?_⟩
  · change (put next 45 (number code .I64)).locals[45]? = some _
    simp [put,enough,code]
  · simpa using EchoCounter.guardResult f cap count (load 46 (by decide)) (load 47 (by decide))
  · generalize saved s (status rs (net listener)) = t
    cbv

#print axioms shutdown
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Listener
