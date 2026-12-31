import HostTypedClockSchedule
import HostTypedClockFamily

/-! Reconstruct the clock transcript from the original typed run. The
    host histories are read in order with the active instruction. This
    reconstruction uses neither the scheduler nor the interleaved player. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q : Raw.Config C}
    {r : Reading}

abbrev Out (C S : Type) := Raw.Full.Answer C S Raw.Full.Value
variable {S : Type} {eng : Engine S} {view : S → Machine.Memory obs}

def readings (view : S → Machine.Memory obs) (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) :
    Raw.Config C → S → List Raw.Advice → List S →
      List Reading
  | q,m,a::as,u::us => inspect cur p q (view m) :: readings view cur p b (Raw.step cur p b a q).state u as us
  | _,_,_,_ => []

def forecast (codes : Codes Raw.Full.Value) : Meter → List Reading → Option Meter
  | t,[] => some t
  | t,r::rs => if r.accept codes t.now then forecast codes (t.advance r) rs else none

def answers (idle v : Raw.Full.Value) (rs : List Reading) (xs : List Raw.Advice) :=
  List.zipWith Reading.issue rs (supply idle v xs)

def PlaybackOf (eng : Engine S) (view : S → Machine.Memory obs) (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value) (n : Nat)
    (q : Raw.Config C) (m : S) (t : Meter) (out : Out C S) :=
  let rs := readings view cur p b q m out.choices out.history
  let xs := answers idle out.value rs out.choices
  let replay := single seed t q
  out.choices ≠ [] ∧ rs.length = out.choices.length ∧
    playWith eng view cur p f b codes idle n replay m = (forecast codes t rs).map (fun u =>
      ⟨terminal seed u out.value out.state.ticks,out.memory,xs,out.history⟩) ∧
    ∀ u, forecast codes t rs = some u →
      run cur p b codes replay xs = terminal seed u out.value out.state.ticks

variable {m : S} {n : Nat} {out : Out C S}

/-- For every successful drive, the scheduler receives the exact host
    statuses and agrees on final memory, ticks and return. A mismatched
    sleep status or an unwakeable future deadline causes a refusal. -/
theorem playbackWith (compat : Compatible eng view)
    (ok : Raw.Full.drive cur eng p f b n q m = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value) (t : Meter) :
    PlaybackOf eng view cur p f b codes seed idle n q m t out := by
  unfold PlaybackOf
  induction n generalizing q m out t with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i room
    have free : Raw.Full.spent cur b q = false := by simpa using room
    split at ok <;> try contradiction
    rename_i d effect
    have fact := compat.valid (q := q) effect
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := q) compat.law effect
    have hit : (single seed t q).stack (single seed t q).pool.current.id = some q := rfl
    have now : (single seed t q).pool.now = t.now := rfl
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i status absent
      let next := (Raw.step cur p b d.advice q).state
      cases rest : Raw.Full.drive cur eng p f b n next d.data with
      | rejected =>
        unfold next at rest
        rw [rest] at ok; contradiction
      | success later =>
        unfold next at rest
        rw [rest] at ok
        cases ok
        obtain ⟨nonempty,len,played,replay⟩ := ih rest (t.advance (inspect cur p q (view m)))
        have more : later.choices.isEmpty = false := by
          cases h : later.choices with
          | nil => exact False.elim (nonempty h)
          | cons => rfl
        simp only [readings,List.length_cons,len,ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
        rw [playWith]
        simp only [hit,Option.bind_eq_bind,Option.bind_some,effect,free,shape,status,absent,
          Option.getD_none,now,forecast,answers,supply,more,Bool.false_eq_true,↓reduceIte,
          List.zipWith_cons_cons]
        cases accept : (inspect cur p q (view m)).accept codes t.now with
        | false => simp
        | true =>
          have one := running seed idle fact alone quiet free accept status
          simp only [project] at one
          constructor
          · simp only [one,played,↓reduceIte]
            cases forecast codes (t.advance (inspect cur p q (view m)))
              (readings view cur p b next d.data later.choices later.history) <;> rfl
          · intro u good
            simp only [run,List.foldl_cons,one]
            exact replay u good
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i finish
      cases ok
      obtain ⟨other,one⟩ := returned (codes := codes) (t := t) seed v fact alone quiet val status
      simp only [other,project] at one
      simp only [readings,other,forecast,answers,supply,Reading.accept,Meter.advance,List.isEmpty_nil,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.length_cons,List.length_nil,↓reduceIte]
      refine ⟨by simp,trivial,?_,?_⟩
      · rw [playWith]
        simp only [hit,Option.bind_eq_bind,Option.bind_some,effect,free,shape,status,val,finish,
          Option.getD_some,other,Reading.accept,one,Bool.false_eq_true,↓reduceIte,terminal,Meter.pool]
        rfl
      · intro u same
        cases same
        exact one

theorem playback {m : Machine.Memory obs} {out : Out C (Machine.Memory obs)}
    (ok : Raw.Full.drive cur (Machine.engine obs) p f b n q m = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value) (t : Meter) :
    PlaybackOf (Machine.engine obs) id cur p f b codes seed idle n q m t out :=
  playbackWith (direct obs) ok codes seed idle t

theorem reservePlayback {m : HostBox.Memory obs} {out : Out C (HostBox.Memory obs)}
    {oracle : HostBox.Oracle}
    (ok : Raw.Full.drive cur (HostReserve.engine obs oracle) p f b n q m = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value) (t : Meter) :
    PlaybackOf (HostReserve.engine obs oracle) HostBox.Memory.host cur p f b
      codes seed idle n q m t out :=
  playbackWith (allocating obs oracle) ok codes seed idle t

#print axioms playbackWith
#print axioms playback
#print axioms reservePlayback
end Makoto.S1.Cooperative.Network.Typed.Clock
