import EchoBuffer

/-! Trace the frame, send and shift calls in a single service round.
    An unsuccessful prefix write counts toward the total but never
    triggers a shift. Only the send may advance the host state. -/
namespace Makoto.S1.Raw.Full.Goal.EchoBuffer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Call (p : Program) (i : Nat) (args : List Value) (input : Calls.Oracle)
    (post : Calls.Good → Prop) : Prop :=
  ∃ b fuel out, Calls.enter p i args b fuel input = .success out ∧
    post out ∧ Calls.Ensures p i args b fuel out input

theorem perform {p : Program} {i : Nat} {args : List Value} {post : Calls.Good → Prop}
    (total : EchoTyped.Returns p i args post) (input : Calls.Oracle) : Call p i args input post := by
  obtain ⟨_,code,_,_,run⟩ := total
  obtain ⟨d,t,execute⟩ := run input
  let b := Budget.mk t d
  let fuel := rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) + 1
  exact ⟨b,fuel,execute b (Nat.le_refl d) (Nat.le_refl t) fuel (Nat.lt_succ_self _)⟩

def Frame (p : Program) (input : Calls.Oracle) (xs : List Int) (u k : Nat) :=
  Call p 20 [EchoParse.input (view xs u),number 4096 .Usize] input fun out =>
    out.value = number k .Usize ∧ k = first xs u ∧
    out.memory.live.store.locals[0]? = some (EchoParse.input (view xs u))

def Shift (p : Program) (input : Calls.Oracle) (xs : List Int) (u k : Nat) (ys : List Int) :=
  Call p 6 (EchoShiftInput.args xs k u) input fun out =>
    out.value = Full.unit ∧ out.memory.live.store.locals[0]? = some (EchoParse.input ys) ∧
    Ready ys (u-k) ∧ view ys (u-k) = (view xs u).drop k

variable {p : Program} {xs ys : List Int} {u k : Nat} {input : Calls.Oracle}

theorem frameRun (ready : Ready xs u) (frames : EchoTyped.Frames p) (stream : Calls.Oracle) :
    Frame p stream xs u (first xs u) := by
  obtain ⟨b,n,out,run,⟨val,mem⟩,post⟩ := perform (ready.frame frames) stream
  exact ⟨b,n,out,run,⟨val,rfl,mem⟩,post⟩

theorem shiftRun (ready : Ready xs u) (shifts : EchoTyped.Shifts p) (le : k ≤ u) (stream : Calls.Oracle) :
    ∃ ys, Shift p stream xs u k ys ∧ Ready ys (u-k) := by
  obtain ⟨b,n,out,run,⟨val,ys,mem,next,eq⟩,post⟩ := perform (ready.shift shifts le) stream
  exact ⟨ys,⟨b,n,out,run,⟨val,mem,next,eq⟩,post⟩,next⟩

abbrev Send (W : Type) := W → List Int → Nat → W → Nat → Prop

structure Result (W : Type) where
  world : W
  buffer : List Int
  used : Nat
  sent : List Int
  stop : Bool
  attempts : Nat

inductive Drain {W : Type} (p : Program) (input : Calls.Oracle) (send : Send W) :
    W → List Int → Nat → Result W → Prop where
  | empty {w xs} : Drain p input send w xs 0 ⟨w,xs,0,[],false,0⟩
  | wait {w xs u} : 0 < u → Frame p input xs u 0 →
      Drain p input send w xs u ⟨w,xs,u,[],false,1⟩
  | full {w xs u} : 0 < u → Frame p input xs u overflow →
      Drain p input send w xs u ⟨w,xs,u,[],true,1⟩
  | short {w xs u k t s} : 0 < k → k ≤ u → Frame p input xs u k → send w xs k t s → s < k →
      Drain p input send w xs u ⟨t,xs,u,(view xs u).take s,true,1⟩
  | next {w xs u k t ys out} : 0 < k → k ≤ u → Frame p input xs u k → send w xs k t k →
      Shift p input xs u k ys → Drain p input send t ys (u-k) out →
      Drain p input send w xs u
        {out with sent := (view xs u).take k ++ out.sent, attempts := out.attempts + 1}

variable {W : Type} {send : Send W} {w : W} {out : Result W}

def Sends (send : Send W) :=
  ∀ w xs k, EchoParse.Bytes xs → xs.length = 4096 → k ≤ 4096 → ∃ t s, send w xs k t s ∧ s ≤ k

theorem drain (frames : EchoTyped.Frames p) (shifts : EchoTyped.Shifts p)
    (sender : Sends send) (stream : Calls.Oracle) (start : W)
    (ready : Ready xs u) : ∃ r, Drain p stream send start xs u r := by
  induction u using Nat.strongRecOn generalizing xs start with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; exact ⟨_,.empty⟩
    have step := frameRun ready frames stream
    rcases ready.cases with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,le,_⟩
    · rw [eq] at step
      exact ⟨_,.wait (by omega) step⟩
    · rw [eq] at step
      exact ⟨_,.full (by omega) step⟩
    have pos : 0 < first xs n := by omega
    obtain ⟨t,s,ran,bound⟩ := sender start xs _ ready.bytes ready.sized (Nat.le_trans le ready.fits)
    rcases Nat.lt_or_eq_of_le bound with lt | rfl
    · exact ⟨_,.short pos le step ran lt⟩
    obtain ⟨ys,change,next⟩ := shiftRun ready shifts le stream
    obtain ⟨r,rest⟩ := ih (n - first xs n) (by omega) t next
    exact ⟨_,.next pos le step ran change rest⟩

#print axioms drain
end Makoto.S1.Raw.Full.Goal.EchoBuffer
