import HostSpawnRealized

/-! A successful program and state check gives both executable scheduler
    transitions. Dispatch reads the operands from the live frame alone. -/
namespace Makoto.S1.HostSpawn.Decoded
open Raw.Full.Goal Raw.Full.ThreadQuestions Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000

def execute {V F : Type} (f : Schema.Func) (q : Snapshot) :
    Schema.StmtKind → Option (Action Snapshot V F)
  | .Spawn d j args => (request f q d j args).map (issue q)
  | _ => none

variable {p : Schema.Program} {f : Schema.Func} {q : Snapshot} {a : Request}
    {n dst child : Nat} {args : List Schema.Operand} {σ : Sym} {vers : List Nat}
    {out : Out} {V F : Type} [DecidableEq V] {machine : Machine Snapshot V F}
    {r : Pool Snapshot V} {spec : Spec Snapshot V} {root i t : Nat}

omit [DecidableEq V] in
theorem selected (ok : check p f n vers σ q (.Spawn dst child args) = some (a,out)) :
    execute (V := V) (F := F) f q (.Spawn dst child args) = some (issue q a) ∧
      Prepared f q dst child args a ∧ byValue p f σ child args = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,made,_,accepted,rfl,rfl⟩ := ok
  exact ⟨by simp [execute,accepted],prepared accepted,(spawnFrame made).2.2.2⟩

def result (r : Pool Snapshot V) (i t : Nat) (q : Snapshot) (a : Request) :
    Bool → Pool Snapshot V
  | false => r.resume i t (reply q a none)
  | true => fork r i t (reply q a (some r.tasks.next)) a.tag (worker a)

def idFor (r : Pool Snapshot V) (granted : Bool) :=
  if granted then some r.tasks.next else none

variable [Meaning] {R : S1.Value → Image → Prop} {ρ : Valuation}

theorem progress (ok : check p f n vers σ q (.Spawn dst child args) = some (a,out))
    (start : Input p f q σ n ρ R) (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read i = some (.live t q))
    (route : execute f q (.Spawn dst child args) = some (machine.dispatch q)) :
    (∀ state, Fire machine r i t (machine.dispatch q) state ↔
      ∃ flag, state = .running (result r i t q a flag)) ∧
    ∀ flag, let final := result r i t q a flag
            Step machine (.running r) (.running final) ∧ Good permits final ∧
            final.cells = r.cells ∧
            final.tasks.read i = some (.live t (reply q a (idFor r flag))) ∧
            Realized p q a n vers σ args ρ (idFor r flag) out R ∧
            (if flag then
              final.tasks.next = r.tasks.next + 1 ∧
              final.tasks.read r.tasks.next = some (.live child (worker a)) ∧
              ∀ k, Holds permits final k (.worker r.tasks.next child) ↔ k = i
             else final.tasks.next = r.tasks.next ∧ final.tasks.read r.tasks.next = none) := by
  have dispatch := Option.some.inj (route.symm.trans (selected ok).1)
  have exactSteps : ∀ state, Fire machine r i t (machine.dispatch q) state ↔
      ∃ flag, state = .running (result r i t q a flag) := by
    intro state
    rw [dispatch,outcomes]
    simp only [Bool.exists_bool,result]
  refine ⟨exactSteps,fun flag => ?_⟩
  have ran := (exactSteps _).mpr ⟨flag,rfl⟩
  obtain ⟨step,aligned,cells,res⟩ := fire ok start good valid live dispatch ran
  refine ⟨step,aligned,cells,?_⟩
  cases flag
  · rcases res with ⟨active,next,empty,real⟩ | ⟨_,next,_⟩
    · exact ⟨active,real,next,empty⟩
    · simp [result,Pool.resume,Table.put] at next
  · rcases res with ⟨_,next,_⟩ | ⟨active,next,new,right,real⟩
    · simp [result,fork,Pool.resume,Table.put,Table.push] at next
    · exact ⟨active,real,next,new,right⟩

#print axioms progress
end Makoto.S1.HostSpawn.Decoded
