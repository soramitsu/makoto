import HostSpawnRequest
import ThreadSpawnPost

/-! The generator erases task ids. Execute the same argument list in
    the frame store, prove alignment for both results, and retain the
    actual id and exclusive right in the live scheduler. -/
namespace Makoto.S1.HostSpawn.Decoded
open Raw.Full.Goal Raw.Full.ThreadQuestions Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000

def check (p : Schema.Program) (f : Schema.Func) (n : Nat) (vers : List Nat)
    (σ : Sym) (q : Snapshot) : Schema.StmtKind → Option (Request × Out)
  | .Spawn dst child args => do
    let out ← spawn p f n vers σ dst child args
    let a ← request f q dst child args
    return (a,out)
  | _ => none

variable [Meaning] {p : Schema.Program} {f : Schema.Func} {q : Snapshot} {a : Request}
    {n dst child : Nat} {args : List Schema.Operand} {σ : Sym} {vers : List Nat}
    {R : S1.Value → Image → Prop} {ρ : Valuation} {out : Out}

structure Input (p : Schema.Program) (f : Schema.Func) (q : Snapshot)
    (σ : Sym) (n : Nat) (ρ : Valuation) (R : S1.Value → Image → Prop) : Prop where
  fresh : σ.low n = true
  width : σ.cur.length = f.locals.length
  typed : Typed p ρ
  facts : ∀ t ∈ σ.facts, t.holds p ρ
  slots : relates (SpawnPost.aligns p R ρ) q.slots σ
  answers : ∀ j, R (answer j) (SpawnPost.value j)

def Realized (p : Schema.Program) (q : Snapshot) (a : Request) (n : Nat)
    (vers : List Nat) (σ : Sym) (args : List Schema.Operand) (ρ : Valuation)
    (j : Option TaskId) (out : Out) (R : S1.Value → Image → Prop) :=
  ∃ τ, SpawnPost.Result p n a.dst vers σ args ρ j out τ ∧
    relates (SpawnPost.aligns p R (SpawnPost.valuation ρ n j)) (reply q a j).slots τ

theorem both (ok : check p f n vers σ q (.Spawn dst child args) = some (a,out))
    (start : Input p f q σ n ρ R) :
    Prepared f q dst child args a ∧ ∀ j, Realized p q a n vers σ args ρ j out R := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,made,_,accepted,rfl,rfl⟩ := ok
  have h := prepared accepted
  refine ⟨h,fun j => ?_⟩
  obtain ⟨os,xs,translate,read,_,_⟩ := h.arguments
  have aligned := residual (R := SpawnPost.aligns p R ρ) trivial start.slots translate read
  rw [← h.target] at made
  obtain ⟨τ,post⟩ := SpawnPost.realized made start.fresh start.width start.typed start.facts j
  exact ⟨τ,post,SpawnPost.transport post start.fresh aligned (start.answers j) q⟩

variable {V F : Type} [DecidableEq V] {machine : Machine Snapshot V F}
    {r after : Pool Snapshot V} {spec : Spec Snapshot V} {root i t : Nat}

theorem fire (ok : check p f n vers σ q (.Spawn dst child args) = some (a,out))
    (start : Input p f q σ n ρ R) (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read i = some (.live t q)) (dispatch : machine.dispatch q = issue q a)
    (ran : Fire machine r i t (machine.dispatch q) (.running after)) :
    Step machine (.running r) (.running after) ∧ Good permits after ∧ after.cells = r.cells ∧
    ((after.tasks.read i = some (.live t (reply q a none)) ∧
      after.tasks.next = r.tasks.next ∧ after.tasks.read r.tasks.next = none ∧
      Realized p q a n vers σ args ρ none out R) ∨
     (after.tasks.read i = some (.live t (reply q a (some r.tasks.next))) ∧
      after.tasks.next = r.tasks.next + 1 ∧
      after.tasks.read r.tasks.next = some (.live child (worker a)) ∧
      (∀ k, Holds permits after k (.worker r.tasks.next child) ↔ k = i) ∧
      Realized p q a n vers σ args ρ (some r.tasks.next) out R)) := by
  refine ⟨.schedule live ran,?_⟩
  rw [dispatch] at ran
  obtain ⟨h,res⟩ := both ok start
  obtain ⟨good',cells,branches⟩ := preserved h.checked good valid live ran
  rw [h.workerId] at branches
  refine ⟨good',cells,?_⟩
  rcases branches with ⟨active,next,empty⟩ | ⟨active,next,new,right⟩
  · exact .inl ⟨active,next,empty,res none⟩
  · exact .inr ⟨active,next,new,right,res _⟩

end Makoto.S1.HostSpawn.Decoded
