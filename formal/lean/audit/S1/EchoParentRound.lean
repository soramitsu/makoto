import EchoParentPoll
import EchoPendingMachine

/-! Couple the concrete accept status and saturation operation to the
    task dispatcher's accepted count. After a successful accept the
    next step is a fork, which may itself fail. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

open EchoCounter.Accepted
open EchoReceive (Trace)

theorem Clean.writable (h : Clean s) (i : Nat) (small : i ≤ 30) : EchoCounter.writable s i := by
  have bound := Nat.lt_of_le_of_lt small h.inside
  exact ⟨_,List.getElem?_eq_getElem bound,h.owners _ _ (List.getElem?_eq_getElem bound)⟩

variable {fd tag : Int} {cap n : Nat}

theorem saturating (le : n ≤ EchoCounter.ceiling) :
    min ((n : Int) + 1) top = (EchoCounter.increment n : Int) := by
  unfold EchoCounter.increment
  unfold EchoCounter.ceiling at *
  unfold top
  split <;> omega

theorem toFork (valid : EchoCounter.Accepted.accepts f = true) (h : Poll s fd cap tag n)
    (le : n ≤ EchoCounter.ceiling) (socket : s.locals[27]? = some (number x .I64)) :
    ∃ u, tick f s = .ok u ∧ Poll u fd cap tag (EchoCounter.increment n) ∧
      u.locals[27]? = some (number x .I64) ∧
      (∀ i, i ≠ 22 → i ≠ 29 → i ≠ 30 → u.locals[i]? = s.locals[i]?) := by
  obtain ⟨ran,there,rest⟩ := EchoCounter.Accepted.advance valid h.count (h.toClean.writable 29 (by decide))
    (h.toClean.writable 30 (by decide)) h.bound
  refine ⟨_,ran,?_,(rest 27 (by decide) (by decide) (by decide)).trans socket,rest⟩
  have after := h.toClean.write 29 (EchoReceive.bitFree (decide ((n : Int) < top)))
  have next := after.write 30 (EchoReceive.numberFree (min ((n : Int)+1) top) .U64)
  have clean : Clean (EchoCounter.Accepted.result s n) := next.write 22 (EchoReceive.numberFree ..)
  rw [saturating le] at there
  have fits := EchoCounter.Accepted.fits (n+1)
  rw [Int.natCast_add,Int.natCast_one,saturating le] at fits
  refine ⟨clean,h.positive,h.signed,(rest 3 (by decide) (by decide) (by decide)).trans h.limit,
    (rest 5 (by decide) (by decide) (by decide)).trans h.listener,
    (rest 21 (by decide) (by decide) (by decide)).trans h.parent,there,fits,?_⟩
  unfold available
  rw [rest 26 (by decide) (by decide) (by decide)]
  exact h.openSlot

def Request (p : Schema.Program) (f : Func) (m : Calls.State)
    (fd tag : Int) (cap n : Nat) (a : Spans) (s : Store)
    (w : Effects.World) (rs : Machine.Tape obs) : Prop :=
  let z := status rs (acceptSite fd)
  ∃ t, Trace p (replyPath a z) (action m s w rs)
      (action m t (Host.charge (acceptSite fd).call.op w) (Machine.tail rs)) ∧
    Poll t fd cap tag n ∧ t.locals[27]? = some (number z .I64) ∧ Data.inRange .I64 z = true ∧
    ((z < 0 ∧ EchoCounter.accepted n (number z .I64) = .accept n) ∨
     (0 ≤ z ∧ EchoCounter.accepted n (number z .I64) = .fork (EchoCounter.increment n) ∧
       ∃ u, tick f t = .ok u ∧ Poll u fd cap tag (EchoCounter.increment n) ∧
         u.locals[27]? = some (number z .I64)))

theorem request (who : Caller p f m) (valid : EchoCounter.Accepted.accepts f = true) (checked : acceptOK p f = true)
    (h : Poll s fd cap tag n) (le : n ≤ EchoCounter.ceiling)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    Request p f m fd tag cap n a s w rs := by
  obtain ⟨t,trace,next,socket,_,type⟩ := accept who checked h a w rs
  refine ⟨t,trace,next,socket,type,?_⟩
  by_cases bad : status rs (acceptSite fd) < 0
  · exact .inl ⟨bad,by simp [EchoCounter.accepted,number,Int.not_le.mpr bad]⟩
  · obtain ⟨u,ran,after,slot,_⟩ := toFork valid next le socket
    exact .inr ⟨by omega,by simp [EchoCounter.accepted,number,Int.not_lt.mp bad],u,ran,after,slot⟩

theorem sameGuard (cap n : Nat) : stops cap n = EchoCounter.closing cap n := by
  by_cases eq : cap = 0 <;> simp [stops,EchoCounter.closing,eq]

theorem round (who : Caller p f m) (valid : EchoCounter.Accepted.accepts f = true) (checked : acceptOK p f = true)
    (h : Poll s fd cap tag n) (le : n ≤ EchoCounter.ceiling)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (testPath a cap n) (action m s w rs) (action m t w rs) ∧
      Poll t fd cap tag n ∧ t.locals[24]? = some (bit (EchoCounter.closing cap n)) ∧
      (if EchoCounter.closing cap n then
        ∀ j cell, EchoCounter.dispatch f cap j cell (.accept n) = .next (.poll n)
      else
        (∀ j cell, EchoCounter.dispatch f cap j cell (.accept n) =
          .host (fun _ => True) (EchoCounter.accepted n)) ∧ Request p f m fd tag cap n a t w rs) := by
  obtain ⟨t,pre,next,condition⟩ := test who h a w rs
  rw [sameGuard] at condition
  refine ⟨t,pre,next,condition,?_⟩
  split
  · rename_i close
    simp [EchoCounter.dispatch,close]
  · rename_i more
    exact ⟨by simp [EchoCounter.dispatch,more],request who valid checked next le a w rs⟩

theorem first (who : Caller p f m) (valid : EchoCounter.Accepted.accepts f = true) (checked : acceptOK p f = true)
    (h : Poll s fd cap tag 0) (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (testPath a cap 0) (action m s w rs) (action m t w rs) ∧
      Poll t fd cap tag 0 ∧ t.locals[24]? = some (bit false) ∧ Request p f m fd tag cap 0 a t w rs := by
  have guard : EchoCounter.closing cap 0 = false := by simp [EchoCounter.closing]
  obtain ⟨t,trace,next,slot,run⟩ := round (n := 0) who valid checked h (Nat.zero_le _) a w rs
  rw [guard,if_neg (by decide : ¬false = true)] at run
  rw [guard] at slot
  exact ⟨t,trace,next,slot,run.2⟩

#print axioms round
#print axioms first
end Makoto.S1.HostLive.StaticFlow.EchoParent
