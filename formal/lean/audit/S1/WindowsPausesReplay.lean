import WindowsPausesInput
import WindowsPausesCapacity

/-! A separate tree for each admissible argument tuple avoids
    extending short paths to match unrelated invocations. Replay
    regenerates the full ordered record and checks both contracts.
    No caller-supplied length, read count or verdict is trusted. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Word oracle)
open Domain (Plan Tuple)
open Invocation (Request Report)

abbrev Transcript := List (Word × Domain.Evidence)
abbrev Leaf := Word × Domain.Evidence × Bool

def request (q : Request) (args : Tuple) (x : Word) : Request :=
  {q with args, input := oracle x}

def sample (k : Nat) (d : Plan) (q : Request) (args : Tuple) (x : Word) :
    Option (Nat × Domain.Evidence × Bool) := do
  let u := request q args x
  let a ← row k d u
  let used ← count k d.core d.entry q.budget args u.input a.yes a.no
  return (used,⟨args,a.grant,a.refusal⟩,Invocation.accepts u a)

def eraseVerdicts (es : List Leaf) : Transcript :=
  es.map (fun e => (e.1,e.2.1))

def collect (k : Nat) (d : Plan) (q : Request) (cap : Nat) (check : Bool) (args : Tuple) :
    Option Transcript := do
  let es ← walk (sample k d q args) cap [[]]
  guard (!check || es.all (fun e => e.2.2))
  return eraseVerdicts es

def record (k : Nat) (d : Plan) (q : Request) (cap : Nat) : Option (List Transcript) :=
  d.inputs.mapM (collect k d q cap false)

def replay (k : Nat) (bs : List UInt8) (q : Request) (limit cap : Nat)
    (ts : List Transcript) : Option Plan := do
  let d ← Domain.prepare bs q.depth limit
  let actual ← d.inputs.mapM (collect k d q cap true)
  guard (actual = ts)
  return d

variable {k limit cap n : Nat} {d : Plan} {q : Request} {args : Tuple} {x : Word}
    {e : Domain.Evidence} {pass check : Bool} {t : Transcript}
    {ts : List Transcript} {bs : List UInt8}

theorem sampled :
    sample k d q args x = some (n,e,pass) ↔
      ∃ a, row k d (request q args x) = some a ∧
        count k d.core d.entry q.budget args (oracle x) a.yes a.no = some n ∧
        e = ⟨args,a.grant,a.refusal⟩ ∧ pass = Invocation.accepts (request q args x) a := by
  simp only [sample,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a,ok,used,hit,rfl,rfl,rfl⟩
    exact ⟨a,ok,hit,rfl,rfl⟩
  rintro ⟨a,ok,hit,rfl,rfl⟩
  exact ⟨a,ok,n,hit,rfl,rfl,rfl⟩

theorem collected :
    collect k d q cap check args = some t ↔
    ∃ es, walk (sample k d q args) cap [[]] = some es ∧
      (check = true → ∀ e ∈ es, e.2.2 = true) ∧ t = eraseVerdicts es := by
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true]
  constructor
  · rintro ⟨es,hit,_,h,rfl⟩
    exact ⟨es,hit,fun hv => h.resolve_left (by simp [hv]),rfl⟩
  rintro ⟨es,hit,h,rfl⟩
  exact ⟨es,hit,(),by cases check <;> simp_all,rfl⟩

theorem replayed : replay k bs q limit cap ts = some d ↔
    Domain.prepare bs q.depth limit = some d ∧ d.inputs.mapM (collect k d q cap true) = some ts := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨d,ok,es,hit,_,rfl,rfl⟩
    exact ⟨ok,hit⟩
  rintro ⟨ok,hit⟩
  exact ⟨d,ok,ts,hit,(),rfl,rfl⟩

#print axioms sampled
#print axioms collected
#print axioms replayed
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
