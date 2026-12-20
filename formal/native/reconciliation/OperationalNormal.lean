import OperationalStorage

/-!
Bridge for an independently decoded normal instruction. Use the returned
registers only. Every proposed data event is checked against the current
memory and each write is performed explicitly. The endpoint memory
claimed by the decoder is never installed as an input.
-/
namespace NiuePay.OperationalNormal
open SegmentReplay (View)
open OperationalMachine OperationalEffects
open OperationalStep (MemoryEvent Normal applyEvents)
open HiddenSupport (fetch)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Consistent (body : Normal) : Prop :=
  ∀ v w t, (body v w).2 = some t → applyEvents v.mem (body v w).1 = some t.mem

def check : List MemoryEvent → Script → Script
  | [], rest => rest
  | e::log, rest => .issue (.checkByte e) (check log rest)

def complete : Option View → Script
  | none => .trap
  | some v =>
    .issue (.pure fun f => ⟨v.pc,v.sp,v.nzcv,v.x,v.q,f.tmp⟩) .finish

def ofNormal (body : Normal) : Program :=
  fun v w => ⟨[],check (body v w).1 (complete (body v w).2)⟩

theorem events {s : Slots} {x : Banks} {log : List MemoryEvent} {mem : SegmentRetail.Bytes}
    (ok : applyEvents s.v.mem log = some mem) (rest : Script) :
    execute [] (check log rest) (s,x) =
      let q := execute [] rest (s.memory mem,x)
      (log.map Event.memory ++ q.1,q.2) := by
  induction log generalizing s with
  | nil =>
    have eq : s.v.mem = mem := Option.some.inj ok
    rw [← eq]
    rfl
  | cons e log ih =>
    rw [OperationalStep.next] at ok
    cases h : OperationalStep.access s.v.mem e with
    | none => rw [h] at ok; cases ok
    | some m =>
      rw [h,Option.bind_some] at ok
      have next := ih (s := s.memory m) ok
      simp only [check,execute,tick,h,join,next,List.map_cons]
      rfl

theorem trapped (s : Slots) (x : Banks) (log : List MemoryEvent) :
    (execute [] (check log .trap) (s,x)).2 = none := by
  induction log generalizing s with
  | nil => rfl
  | cons e log ih =>
    simp only [check,execute,tick]
    cases OperationalStep.access s.v.mem e with
    | none => rfl
    | some m => exact ih (s.memory m)

theorem sourced (body : Normal) : Sourced (ofNormal body) := by
  intro v w _
  change authorized _ (check _ (complete _))
  generalize (body v w).1 = log
  induction log with
  | nil =>
    cases (body v w).2
    · trivial
    · exact ⟨by simp [root],trivial⟩
  | cons e es ih =>
    exact ⟨by simp [root],ih⟩

variable {body : Normal} {s : CPU} {t : View} {w : Nat}

/-- A consistent normal instruction in the enabled mode has precisely
the claimed successor and the claimed chronological data trace. -/
theorem accepted (valid : Consistent body)
    (mode : s.banks.control 27 = 0) (read : fetch s.view = some w)
    (ok : (body s.view w).2 = some t) :
    cycle (ofNormal body) s = (.read (.control 27) 0 ::
      (body s.view w).1.map Event.memory,some ⟨t,s.banks⟩) := by
  have bytes := valid _ _ _ ok
  simp only [cycle,mode,if_true,afterFetch,read,ofNormal,ok,
    events (s := slots s.view) (x := s.banks) bytes]
  simp only [complete,execute,tick,join,List.append_nil]
  rfl

theorem rejected (mode : s.banks.control 27 = 0) (read : fetch s.view = some w)
    (no : (body s.view w).2 = none) :
    (machine (ofNormal body)).step s = none := by
  simp only [machine,cycle,mode,if_true,afterFetch,read,ofNormal,no,complete,trapped]

def routed (body : Normal) (s : CPU) : Option CPU := do
  if s.banks.control 27 ≠ 0 then none
  else
    let w ← fetch s.view
    let v ← (body s.view w).2
    return ⟨v,s.banks⟩

theorem runStep (valid : Consistent body) (u : CPU) :
    (machine (ofNormal body)).step u = routed body u := by
  by_cases h : u.banks.control 27 = 0
  · cases f : fetch u.view with
    | none => simp [machine,cycle,afterFetch,routed,h,f]
    | some word =>
      cases c : (body u.view word).2 with
      | none => rw [rejected h f c];simp [routed,h,f,c]
      | some v =>
        change (cycle _ _).2 = _
        rw [accepted valid h f c]
        simp [routed,h,f,c]
  · simp [machine,cycle,routed,h]

theorem decoder (valid : Consistent body) (u : CPU) :
    HiddenState.eval (decode (ofNormal body) u.view) u.banks.cells =
      ((cycle (ofNormal body) u).1.filterMap action,(routed body u).map project) := by
  rw [exactStep,← runStep valid]
  rfl

theorem controls (v : View) (x : Banks) (bad : x.control 27 ≠ 0) (f : Normal) :
    (machine (ofNormal f)).step ⟨v,x⟩ = none ∧
    (cycle (ofNormal f) ⟨v,x⟩).1 = [.read (.control 27) (x.control 27)] := by
  simp [machine,cycle,bad]

#print axioms events
#print axioms trapped
#print axioms sourced
#print axioms accepted
#print axioms rejected
#print axioms runStep
#print axioms decoder
#print axioms controls
end NiuePay.OperationalNormal
