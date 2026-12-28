import HostConditionProof
import DataBytes

/-! Relate generated conditions to execution at a function read from
    canonical bytes. Every success includes the ownership, control and
    intermediate store guarantees of the existing driver. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

def initial (p : Schema.Program) (i : Nat) (args : List Raw.Full.Value) :
    Option (Func × Raw.Config Raw.Window × Store) := do
  let f ← p.fns[i]?
  let c ← Raw.beginAt Raw.machine p i
  let s ← Calls.prepare p f args
  return (f,c,s)

abbrev Contract := Schema.Program → Func → Machine.Goal Raw.Window

def conditions (p : Schema.Program) (i : Nat) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (obs : Obs) (w : Effects.World) (b : Raw.Budget)
    (n : Nat) (limit : Bool) (post : Contract) : Prop :=
  0 < b.depth ∧ match initial p i args with
    | none => False
    | some (f,c,s) => generate Raw.machine p f obs b limit (post p f) n c (Calls.boot f i s b input) w

def satisfies (p : Schema.Program) (i : Nat) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (obs : Obs) (w : Effects.World) (b : Raw.Budget)
    (n : Nat) (limit : Bool) (post : Contract) : Prop :=
  0 < b.depth ∧ ∃ f c s,
    p.fns[i]? = some f ∧ Raw.beginAt Raw.machine p i = some c ∧ Calls.prepare p f args = some s ∧
    ∀ tape : Tape obs,
      let start : Memory obs := ⟨Calls.boot f i s b input,w,tape⟩
      match drive Raw.machine (engine obs) p f b n c start with
      | .rejected why .. => why = .limit ∧ limit = true
      | .success out => Raw.Full.Correct Raw.machine (engine obs) p f b c start out ∧
          post p f out.state out.memory.calls out.memory.world out.value

variable {i : Nat} {args : List Raw.Full.Value} {input : Calls.Oracle} {post : Contract}
  {bs : List UInt8}

theorem functionIff :
    conditions p i args input obs w b n limit post ↔
      satisfies p i args input obs w b n limit post := by
  constructor
  · rintro ⟨depth,ok⟩
    cases read : initial p i args with
    | none => rw [read] at ok; contradiction
    | some triple =>
      obtain ⟨f,c,s⟩ := triple
      rw [read] at ok
      simp only [initial,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at read
      obtain ⟨g,idx,z,start,t,store,rfl,rfl,rfl⟩ := read
      refine ⟨depth,g,z,t,idx,start,store,fun tape => ?_⟩
      have holds := equivalent.mp ok tape
      have first := Calls.bootFirst (fid := i) (b := b) (input := input) store
      dsimp only
      cases ran : drive Raw.machine (engine obs) p g b n z ⟨Calls.boot g i t b input,w,tape⟩ with
      | rejected => rw [ran] at holds; exact holds
      | success out =>
        rw [ran] at holds
        have distinct : (Calls.engine.books (Calls.boot g i t b input)).Nodup := by
          rw [first.1]; exact first.2
        exact ⟨Machine.correct distinct ran,holds⟩
  · rintro ⟨depth,g,z,t,idx,start,store,ok⟩
    refine ⟨depth,?_⟩
    have read : initial p i args = some (g,z,t) := by simp [initial,idx,start,store]
    rw [read]
    apply equivalent.mpr
    intro tape
    specialize ok tape
    dsimp only at ok
    cases ran : drive Raw.machine (engine obs) p g b n z ⟨Calls.boot g i t b input,w,tape⟩ with
    | rejected => rw [ran] at ok; exact ok
    | success => rw [ran] at ok; exact ok.2

def fromBytes (bs : List UInt8) (i : Nat) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (obs : Obs) (w : Effects.World) (b : Raw.Budget)
    (n : Nat) (limit : Bool) (post : Contract) : Prop :=
  ∃ p, Raw.decodeAll bs = some p ∧ conditions p i args input obs w b n limit post

theorem sound (ok : fromBytes bs i args input obs w b n limit post) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧ satisfies p i args input obs w b n limit post := by
  obtain ⟨p,read,goals⟩ := ok
  exact ⟨p,Raw.uniqueAt read,functionIff.mp goals⟩

#print axioms functionIff
#print axioms sound
end Makoto.S1.HostLive.Machine.VC
