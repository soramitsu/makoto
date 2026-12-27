import EchoParentHost

/-! The accept loop's guard and one direct operating-system call.
    A capped iteration consumes no reply. An accept error consumes
    exactly one and leaves the caller ready to try again. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

open EchoReceive (Trace)
variable {fd cap n tag : Int}

structure Spans where
  ge : Schema.Span
  copy : Schema.Span
  off : Schema.Span
  done : Schema.Span
  retry : Schema.Span

def onCode (a : Spans) : Block :=
  [⟨.Let 25 (.Binary .Ge (.Copy 22) (.Copy 3)),35,a.ge⟩,⟨.Let 24 (.Use (.Copy 25)),36,a.copy⟩]
def offCode (a : Spans) : Block := [⟨.Let 24 (.Use (.Const (.Bool false))),37,a.off⟩]
def doneCode (a : Spans) : Block := [⟨.Break 0,39,a.done⟩]
def retryCode (a : Spans) : Block := [⟨.Continue 0,44,a.retry⟩]

def stops (cap n : Int) : Bool := if cap = 0 then false else decide (cap ≤ n)
def testPath (a : Spans) (cap n : Int) : List (Nat × StmtKind × Advice) :=
  [(33,.Let 23 (testZero .Ne),({} : Advice)),
   (34,.If (.Copy 23) (onCode a) (offCode a),{condition := decide (cap ≠ 0)})] ++
  ((if cap = 0 then offCode a else onCode a).map fun x => (x.site,x.kind,({} : Advice))) ++
  [(38,.If (.Copy 24) (doneCode a) [],{condition := stops cap n})] ++
  if stops cap n then [(39,.Break 0,({} : Advice))] else []

def replyPath (a : Spans) (z : Int) : List (Nat × StmtKind × Advice) :=
  [(40,acceptOp,({} : Advice)),(41,.Let 27 (.Use (.Copy 26)),({} : Advice)),
   (42,.Let 28 (negative 27),({} : Advice)),(43,.If (.Copy 28) (retryCode a) [],{condition := decide (z < 0)})] ++
  if z < 0 then [(44,.Continue 0,({} : Advice))] else []

structure Poll (s : Store) (fd cap tag n : Int) : Prop extends Clean s where
  positive : 0 ≤ fd
  signed : Data.inRange .I64 fd = true
  limit : s.locals[3]? = some (number cap .U64)
  listener : s.locals[5]? = some (number fd .I64)
  parent : s.locals[21]? = some (number tag .U64)
  count : s.locals[22]? = some (number n .U64)
  bound : Data.inRange .U64 n = true
  openSlot : available s 26 = true

theorem Poll.unchanged (h : Poll s fd cap tag n) (clean : Clean t)
    (same : ∀ l, l ≤ 22 ∨ l = 26 → t.locals[l]? = s.locals[l]?) : Poll t fd cap tag n := by
  refine ⟨clean,h.positive,h.signed,(same 3 (by decide)).trans h.limit,
    (same 5 (by decide)).trans h.listener,(same 21 (by decide)).trans h.parent,
    (same 22 (by decide)).trans h.count,h.bound,?_⟩
  unfold available
  rw [same 26 (by decide)]
  exact h.openSlot

theorem test (who : Caller p f m) (h : Poll s fd cap tag n)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (testPath a cap n) (action m s w rs) (action m t w rs) ∧
      Poll t fd cap tag n ∧ t.locals[24]? = some (bit (stops cap n)) := by
  let t23 := put s 23 (bit (decide (cap ≠ 0)))
  have h23 : Clean t23 := h.toClean.write _ (EchoReceive.bitFree ..)
  have slot23 : t23.locals[23]? = some (bit (decide (cap ≠ 0))) := h.toClean.atSlot (by decide) _
  have cmp : compute s (testZero .Ne) = .ok (bit (decide (cap ≠ 0)),s) := zeroTest h.limit false
  have before {out : Store} {after} (rest : Trace p after (action m t23 w rs) (action m out w rs)) :
      Trace p ((33,.Let 23 (testZero .Ne),({} : Advice)) ::
        (34,.If (.Copy 23) (onCode a) (offCode a),{condition := decide (cap ≠ 0)}) :: after)
        (action m s w rs) (action m out w rs) :=
    .step (bindStep who h.toClean (by decide) cmp (bitLive ..))
      (.step (branchStep who slot23 _ _) rest)
  by_cases zero : cap = 0
  · let t24 := put t23 24 (bit false)
    have slot24 : t24.locals[24]? = some (bit false) := h23.atSlot (by decide) _
    have out := h.unchanged (h23.write 24 (EchoReceive.bitFree false))
      (fun i l => (putOther (by omega : 24 ≠ i)).trans (putOther (by omega : 23 ≠ i)))
    have read : compute t23 (.Use (.Const (.Bool false))) = .ok (bit false,t23) := by cbv
    refine ⟨t24,?_,out,by simpa [stops,zero] using slot24⟩
    unfold testPath
    rw [if_pos zero,show stops cap n = false by simp [stops,zero]]
    exact before (.step (bindStep who h23 (by decide : 24 ≤ 30) read (bitLive ..))
      (.step (branchStep who slot24 (doneCode a) []) (.done _)))
  · let t25 := put t23 25 (bit (decide (cap ≤ n)))
    let t24 := put t25 24 (bit (decide (cap ≤ n)))
    have h25 : Clean t25 := h23.write _ (EchoReceive.bitFree ..)
    have slot25 : t25.locals[25]? = some (bit (decide (cap ≤ n))) := h23.atSlot (by decide) _
    have slot24 : t24.locals[24]? = some (bit (decide (cap ≤ n))) := h25.atSlot (by decide) _
    have out := h.unchanged (h25.write 24 (EchoReceive.bitFree (decide (cap ≤ n))))
      (fun i l => (putOther (by omega : 24 ≠ i)).trans
        ((putOther (by omega : 25 ≠ i)).trans (putOther (by omega : 23 ≠ i))))
    have read : compute t23 (.Binary .Ge (.Copy 22) (.Copy 3)) =
        .ok (bit (decide (cap ≤ n)),t23) := geTest
      ((putOther (by decide : 23 ≠ 3)).trans h.limit) ((putOther (by decide : 23 ≠ 22)).trans h.count)
    have last : Trace p (if decide (cap ≤ n) then [(39,.Break 0,({} : Advice))] else [])
        (action m t24 w rs) (action m t24 w rs) := by
      split
      · exact .step (skip who false) (.done _)
      · exact .done _
    refine ⟨t24,?_,out,by simpa [stops,zero] using slot24⟩
    unfold testPath
    rw [if_neg zero,show stops cap n = decide (cap ≤ n) by simp [stops,zero]]
    exact before (.step (bindStep who h23 (by decide : 25 ≤ 30) read (bitLive ..))
      (.step (useStep who h25 (by decide : 24 ≤ 30) slot25 (bitLive ..))
        (.step (branchStep who slot24 (doneCode a) []) last)))

theorem accept (who : Caller p f m) (ok : acceptOK p f = true) (h : Poll s fd cap tag n)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    let site := acceptSite fd
    let z := status rs site
    ∃ t, Trace p (replyPath a z) (action m s w rs)
        (action m t (Host.charge site.call.op w) (Machine.tail rs)) ∧
      Poll t fd cap tag n ∧ t.locals[27]? = some (number z .I64) ∧
      t.locals[28]? = some (bit (decide (z < 0))) ∧ Data.inRange .I64 z = true := by
  intro site z
  let t26 := put s 26 (number z .I64)
  let t27 := put t26 27 (number z .I64)
  let t28 := put t27 28 (bit (decide (z < 0)))
  have h26 : Clean t26 := h.toClean.write _ (EchoReceive.numberFree ..)
  have h27 : Clean t27 := h26.write _ (EchoReceive.numberFree ..)
  have h28 : Clean t28 := h27.write _ (EchoReceive.bitFree ..)
  have slot26 : t26.locals[26]? = some (number z .I64) := h.toClean.atSlot (by decide) _
  have slot27 : t27.locals[27]? = some (number z .I64) := h26.atSlot (by decide) _
  have slot28 : t28.locals[28]? = some (bit (decide (z < 0))) := h27.atSlot (by decide) _
  have prep := acceptReady ok h.listener h.signed h.openSlot h.tickets
  have last : Trace p (if z < 0 then [(44,.Continue 0,({} : Advice))] else [])
      (action m t28 (Host.charge site.call.op w) (Machine.tail rs))
      (action m t28 (Host.charge site.call.op w) (Machine.tail rs)) := by
    split
    · exact .step (skip who true) (.done _)
    · exact .done _
  have keep (i : Nat) (l : i ≤ 22) : t28.locals[i]? = s.locals[i]? :=
    (putOther (by omega : 28 ≠ i)).trans
      ((putOther (by omega : 27 ≠ i)).trans (putOther (by omega : 26 ≠ i)))
  have avail : available t28 26 = true := by
    unfold available t28 t27
    rw [putOther (by decide : 28 ≠ 26),putOther (by decide : 27 ≠ 26),slot26]
    rfl
  refine ⟨t28,?_,⟨h28,h.positive,h.signed,(keep 3 (by decide)).trans h.limit,
    (keep 5 (by decide)).trans h.listener,(keep 21 (by decide)).trans h.parent,
    (keep 22 (by decide)).trans h.count,h.bound,avail⟩,
    (putOther (by decide : 28 ≠ 27)).trans slot27,slot28,signed rs site⟩
  exact .step (hostStep who prep rfl h.tickets w rs) <|
    .step (useStep who h26 (by decide) slot26 (numberLive ..)) <|
    .step (bindStep who h27 (by decide) (negativeTest slot27) (bitLive ..)) <|
    .step (branchStep who slot28 _ _) last

#print axioms test
#print axioms accept
end Makoto.S1.HostLive.StaticFlow.EchoParent
