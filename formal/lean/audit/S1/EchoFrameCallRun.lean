import EchoFrameCallBranch

/-! Separate the two parent traces at the call to frame. Pair the
    observed result of the independent frame run with the caller's
    actual resume operation and the worker's subsequent decisions. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameCall
open Schema HostLive
open EchoReceive (Free put putOther Caller Trace copy)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {xs : List Int} {u k i : Nat} {v : Full.Value} {obs : Machine.Obs}
  {rs : Machine.Tape obs} {w : Effects.World}

open HostLive.StaticFlow

structure Access (p : Schema.Program) (f frame sender : Func) : Prop where
  low : Full.checked f 20 = true
  high : Full.checked f 21 = true
  stop : Calls.writable f 18 = true
  frameFn : p.fns[20]? = some frame
  frameInfo : frameOK p frame = true
  sendFn : p.fns[5]? = some sender
  sendInfo : sendOK p sender = true

structure Start (s : Store) (fd : Int) (xs : List Int) (u acc : Nat) : Prop extends Clear s where
  socket : s.locals[0]? = some (number fd .I64)
  array : s.locals[4]? = some (EchoParse.input xs)
  used : s.locals[5]? = some (number u .Usize)
  previous : s.locals[17]? = some (number acc .U64)
  running : s.locals[18]? = some (bit false)
  ready : EchoBuffer.Ready xs u
  bound : u + acc ≤ 4096

def awaitFrame (s : Store) (u : Nat) := measured (headState s u) u
def returned (s : Store) (u k : Nat) := put (awaitFrame s u) 22 (number k .Usize)

variable {frame sender : Func} {acc sent : Nat}

theorem Start.lent (h : Start s fd xs u acc) :
    Clear (awaitFrame s u) ∧ Full.view (awaitFrame s u) loan true =
      some (EchoParse.input (xs.take u)) := by
  have l : Clear (headState s u) := h.toSlots.put _ (EchoReceive.bitFree ..)
  exact ⟨l.measured _,checkedView l ((putOther (by decide : 19 ≠ 4)).trans h.array) h.ready⟩

theorem same (l : Nat) (lt : l < 19) : (returned s u k).locals[l]? = s.locals[l]? :=
  (putOther (by omega : 22 ≠ l)).trans ((measureSame (by omega) (by omega)).trans
    (putOther (by omega : 19 ≠ l)))

theorem enter (who : Caller p f m) (room : 0 < m.room)
    (access : Access p f frame sender) (h : Start s fd xs u acc)
    (positive : 0 < u) (w : Effects.World) (rs : Machine.Tape obs) :
    Trace p [(23,.Let 19 headOp,({} : Advice))] ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m (headState s u),w,rs⟩ ∧
    readOperand (headState s u) (.Copy 19) = some (bit true,headState s u) ∧
    Trace p [(24,checkOp,({} : Advice)),(25,frameOp,({} : Advice))]
      ⟨Machine.put m (headState s u),w,rs⟩ ⟨toFrame m (awaitFrame s u) frame xs u,w,rs⟩ := by
  obtain ⟨start,guard⟩ := beginHead (w := w) (rs := rs) who h.toSlots h.used
  rw [decide_eq_true positive] at guard
  have l : Clear (headState s u) := h.toSlots.put _ (EchoReceive.bitFree ..)
  have used : (headState s u).locals[5]? = some (number u .Usize) :=
    (putOther (by decide : 19 ≠ 5)).trans h.used
  have arr : (headState s u).locals[4]? = some (EchoParse.input xs) :=
    (putOther (by decide : 19 ≠ 4)).trans h.array
  exact ⟨.step start (.done _),guard,
    .step (rangeStep who l access.low access.high used arr h.ready) <|
      .step (frameStep who room access.frameFn access.frameInfo h.lent.2) (.done _)⟩

structure Decision (s t : Store) (xs : List Int) (u k : Nat) : Prop extends Chosen (returned s u k) t k where
  keepOld : ∀ i, i < 18 → t.locals[i]? = s.locals[i]?
  exactLength : k = EchoBuffer.first xs u

theorem senderReady (who : Caller p f m) (h : Start s fd xs u acc)
    (next : Decision s t xs u k)
    (inside : k ≤ u) (pending : sent ≤ k)
    (live : v.live = true) (owner : v.owners = []) :
    Calls.resume {m.live with store := put t 26 empty} (some 27) [(some ⟨26,[]⟩,v)]
      (number sent .Usize) = some (restored t v sent) ∧
    EchoWriteback.Entry (restored t v sent) xs u k sent acc ∧
    (restored t v sent).locals[0]? = some (number fd .I64) ∧
    (restored t v sent).locals[26]? = some v := by
  have no : k ≠ EchoBuffer.overflow := by
    have := h.ready.fits
    unfold EchoBuffer.overflow
    omega
  have saved : Clear (put t 26 empty) := next.toChosen.toSlots.put _ holeFree
  have done := saved.write 26 owner
  have other (l : Nat) (lt : l < 26) : (restored t v sent).locals[l]? = t.locals[l]? :=
    (putOther (by omega : 27 ≠ l)).trans ((putOther (by omega : 26 ≠ l)).trans
      (putOther (by omega : 26 ≠ l)))
  have sameOld (l : Nat) (lt : l < 18) : (restored t v sent).locals[l]? = s.locals[l]? :=
    (other l (by omega)).trans (next.keepOld l lt)
  have running := next.stopped
  rw [decide_eq_false no] at running
  refine ⟨sendResume who next.toChosen.toSlots live owner sent,?_,
    (sameOld 0 (by decide)).trans h.socket,
    (putOther (by decide : 27 ≠ 26)).trans (saved.atSlot (by decide : 26 ≤ 32) _)⟩
  exact ⟨done.write 27 (EchoReceive.numberFree ..),(sameOld 4 (by decide)).trans h.array,
    (sameOld 5 (by decide)).trans h.used,(sameOld 17 (by decide)).trans h.previous,
    (other 18 (by decide)).trans running,(other 23 (by decide)).trans next.length,
    done.atSlot (by decide) _,pending,inside,h.bound⟩

theorem route (who : Caller p f m) (room : 0 < m.room) (access : Access p f frame sender)
    (h : Start s fd xs u acc) (d : Decision s t xs u k)
    (w : Effects.World) (rs : Machine.Tape obs) :
    (k = 0 ∧ u < 4096 ∧ t.locals[18]? = some (bit false)) ∨
    (k = EchoBuffer.overflow ∧ u = 4096 ∧ t.locals[18]? = some (bit true)) ∨
    (0 < k ∧ k ≤ u ∧ 10 ∈ EchoBuffer.view xs u ∧
      Trace p [(35,sendOp,({} : Advice))] ⟨Machine.put m t,w,rs⟩
        ⟨toSend m t sender fd xs k,w,rs⟩) := by
  have exactK := d.exactLength
  have stopped := d.stopped
  rcases h.ready.cases with zero|over|found
  · have z := exactK.trans zero.1
    rw [decide_eq_false (by unfold EchoBuffer.overflow; omega : k ≠ EchoBuffer.overflow)] at stopped
    exact .inl ⟨z,zero.2.1,stopped⟩
  · have eq := exactK.trans over.1
    rw [decide_eq_true eq] at stopped
    exact .inr (.inl ⟨eq,over.2.1,stopped⟩)
  · have len := exactK.trans found.1
    have small := h.ready.fits
    have inside := found.2.1
    refine .inr (.inr ⟨by omega,by omega,found.2.2,.step ?_ (.done _)⟩)
    exact sendStep who room access.sendFn access.sendInfo d.toChosen.toSlots
      ((d.keepOld 0 (by decide)).trans h.socket) ((d.keepOld 4 (by decide)).trans h.array)
      d.length (d.progress (by omega) (by unfold EchoBuffer.overflow; omega))

theorem execute (who : Caller p f m) (access : Access p f frame sender)
    (h : Start s fd xs u acc) (run : EchoBuffer.Frame p m.input xs u k)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ b fuel out t,
      Calls.enter p 20 (EchoFrameInput.args (xs.take u) 4096) b fuel m.input = .success out ∧
      Calls.Ensures p 20 (EchoFrameInput.args (xs.take u) 4096) b fuel out m.input ∧
      out.value = number k .Usize ∧
      out.memory.live.store.locals[0]? = some (EchoParse.input (xs.take u)) ∧
      Calls.resume {m.live with store := awaitFrame s u} (some 22) [] out.value =
        some (returned s u k) ∧
      Trace p (path a k) ⟨Machine.put m (returned s u k),w,rs⟩ ⟨Machine.put m t,w,rs⟩ ∧
      Decision s t xs u k := by
  obtain ⟨b,fuel,out,ran,⟨value,exactK,kept⟩,post⟩ := run
  have initial := h.lent.1
  have active := (same (s := s) (u := u) (k := k) 18 (by decide)).trans h.running
  have clear : Clear (returned s u k) := initial.write _ (EchoReceive.numberFree ..)
  have here : (returned s u k).locals[22]? = some (number k .Usize) :=
    initial.atSlot (by decide) _
  obtain ⟨t,trace,d⟩ := branch who access.stop clear active here a w rs
  exact ⟨b,fuel,out,t,ran,post,value,kept,value.symm ▸ frameResume who initial k,
    trace,d,fun i lt => (d.keep i lt).trans (same i (by omega)),exactK⟩

#print axioms enter
#print axioms execute
#print axioms route
#print axioms senderReady
end Makoto.S1.Raw.Full.Goal.EchoFrameCall
