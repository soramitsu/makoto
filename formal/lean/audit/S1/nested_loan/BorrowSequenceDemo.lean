import BorrowSequenceCore
import BorrowDispatch

/-! Relay uses the bytes restored by its first call, writes through a
second path, calls fan again, then projects from the new result. Both
calls take place while dispatch retains its outer pair of loans. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
open Fixture Example Windows

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def header (f : Proc) : Proc := {f with setup := [], tail := none}

def lift (f : Proc) : Proc × Block :=
  (header f,match f.tail with
    | none => .done f.setup
    | some (n,p) => .call f.setup n p (.done []))

def relaySig : Proc :=
  {header forwarding with slots := (forwarding.slots ++
    [u8,.Int .Usize,u8,.Int .Usize,.Int .Usize,u8].map slot)}

def fanPlan : Mixed.Plan := ⟨6,none,[],[param 0 true],[]⟩

def between : Regions.Core.Locals := [
  (1,.bind 2 (.load ⟨0,[.field 1,.field 1]⟩)),
  (2,.assign ⟨0,[.field 0,.field 1]⟩ (.copy 2)),
  (3,.bounds 3 (usize 0) ⟨0,[.field 1,.field 0]⟩),
  (4,.bind 4 (.load ⟨1,[.field 1,.field 1]⟩)),
  (5,.assign ⟨0,[.field 1,.field 0,.index 3]⟩ (.copy 4))]

def after (index : Nat) : Regions.Core.Locals := [
  (7,.bounds 5 (usize index) ⟨0,[.field 1,.field 0]⟩),
  (8,.bounds 6 (usize 2) ⟨0,[.field 0,.field 0]⟩),
  (9,.bind 7 (.load ⟨0,[.field 0,.field 0,.index 6]⟩)),
  (10,.assign ⟨0,[.field 1,.field 0,.index 5]⟩ (.copy 7))]

def relayBlock (index : Nat) : Block :=
  .call [] 0 fanPlan (.call between 6 fanPlan (.done (after index)))

def series (index : Nat) : Graph :=
  ⟨types,[none,none,none,none,none,some (lift (helper true)),some (lift (caller 2 2)),
    some (relaySig,relayBlock index),some (lift (dispatcher 0)),some (lift main)],some 9⟩

def rank (id : Nat) := id - 5

def good := (series 1).env rank

theorem reheader {d e : World} {f : Proc} {s : Frame}
    (h : Starts d (header f) s) (eq : d.types = e.types) : Starts e f s :=
  ⟨by rw [←eq]; exact h.valid,h.live,h.vacant,h.positive⟩

theorem relayInputs {s : Frame} (h : Starts good.toWorld relaySig s) :
    ∃ x y u v, s = middle x y u v := by
  obtain ⟨a,first⟩ := h.live 0 (by decide)
  obtain ⟨b,second⟩ := h.live 1 (by decide)
  obtain ⟨u,v,rfl⟩ := payloadShape (h.valid 0 (.Struct 1) _ rfl first)
  obtain ⟨x,y,rfl⟩ := payloadShape (h.valid 1 (.Struct 1) _ rfl second)
  refine ⟨x,y,u,v,?_⟩
  funext i
  match i with
  | 0 => exact first
  | 1 => exact second
  | _+2 => exact h.vacant _ (by simp [relaySig,header,forwarding])

theorem leaf {s : Frame} (h : Starts (world true) (helper true) s) :
    conditions good 5 (header (helper true)) (.done (helper true).setup) s := by
  have passed := helperOK h
  let f := helper true
  change (available f s && (match scan types f.slots f.formals f.setup s with
    | none => false | some _ => true)) = true at passed
  change (scan types f.slots f.formals f.setup s).isSome = true
  cases ran : scan types f.slots f.formals f.setup s with
  | none => rw [ran] at passed; simp at passed
  | some => rfl

theorem cons {d : Env} {i site : Nat} {f child : Proc} {p : Mixed.Plan}
    {xs : Regions.Core.Locals} {s : Frame}
    (target : d.lookup p.id = some child)
    (ran : (scan d.types f.slots f.formals xs s).isSome = true)
    (call : acceptsCall d i f child p ((scan d.types f.slots f.formals xs s).getD s) = true) :
    conditions d i f (.call xs site p (.done [])) s := by
  obtain ⟨saved,eq⟩ := Option.isSome_iff_exists.mp ran
  rw [eq] at call
  exact ⟨_,_,eq,target,call,fun _ _ => rfl⟩

def first (x y u v : Row) : Frame :=
  setSlot (middle x y u v) 0 (some (Fixture.output true u v))

def second (x y u v : Row) : Frame :=
  let t := setSlot (first x y u v) 2 (some (byte 9))
  let t := setSlot t 0
    (some (payload {u with a := v.a,c := 8,flag := 9} {v with flag := 9}))
  let t := setSlot t 3 (some (.num .usize 0))
  let t := setSlot t 4 (some (byte y.flag))
  setSlot t 0
    (some (payload {u with a := v.a,c := 8,flag := 9} {v with a := y.flag,flag := 9}))

def restored (x y u v : Row) : Frame :=
  setSlot (second x y u v) 0
    (some (payload {u with a := y.flag,c := 8,flag := 9} {v with a := y.flag,flag := 9}))

theorem validRelay (x y u v : Row) :
    conditions good 7 relaySig (relayBlock 1) (middle x y u v) := by
  rw [relayBlock,conditions]
  refine ⟨middle x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro t h
  have snap : forecast good fanPlan (middle x y u v) = some (first x y u v) := by rfl
  cases snap.symm.trans h
  rw [conditions]
  refine ⟨second x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro q k
  have next : forecast good fanPlan (second x y u v) = some (restored x y u v) := by rfl
  cases next.symm.trans k
  rfl

theorem covered : Covers good := by
  intro i f lookup s init
  match i with
  | 5 =>
    cases lookup
    exact leaf (reheader (d := good.toWorld) init rfl)
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ := callerInputs (copy := true) (reheader (d := good.toWorld) init rfl)
    apply cons (child := header (helper true)) <;> rfl
  | 7 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := relayInputs init
    exact validRelay x y u v
  | 8 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := good.toWorld) init rfl)
    apply cons (child := relaySig) <;> rfl
  | 9 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

theorem initiated (index : Nat) (x y u v : Row) :
    Starts ((series index).env rank).toWorld (header (dispatcher 0)) (outerInput x y u v) := by
  have h := outerStart 0 x y u v
  exact ⟨h.valid,h.live,h.vacant,h.positive⟩

def updated (y u v : Row) : Value :=
  payload {u with a := y.flag,c := 8,flag := 9} {v with a := y.flag,b := 8,flag := 9}

theorem output (x y u v : Row) :
    ∃ t, Final good 8 (header (dispatcher 0)) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,updated y u v]) ∧
      (∀ out flow g, Run (program good) ((program good).lookup 8).body
        (some (outerInput x y u v)) out flow g →
        g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit)) ∧
      ∀ order, Allowed order → simulate good order 4 8 (outerInput x y u v) = some t := by
  obtain ⟨_,t,result,_,safe,_,_⟩ :=
    (entire covered).2.2 8 (header (dispatcher 0)) rfl _ (initiated 1 x y u v)
  have same : (simulate good plain 4 8 (outerInput x y u v)).bind (· 0) =
      some (.array [payload x y,updated y u v]) := by rfl
  obtain ⟨w,ran,got⟩ := Option.bind_eq_some_iff.mp same
  cases result.exact rfl ordinary ran
  refine ⟨_,result,got,safe,?_⟩
  intro order perm
  exact result.replay rfl perm (by decide)

theorem noLateWrite : ¬ AllGoals (program ((series 6).env rank)) :=
  reject (i := 8) (f := header (dispatcher 0)) rfl
    (initiated 6 sample sample sample sample) rfl

end Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
