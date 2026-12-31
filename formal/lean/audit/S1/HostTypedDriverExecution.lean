import HostTypedDriverResult
import DataFuelStream

/-! Both inputs are admissible and meet the precondition. For
    arbitrary read streams all sufficiently large budgets return
    the predicted byte on both cursors and on both schedulers. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
open Cooperative.Network.Typed

theorem read {bs : List UInt8} {u : Groups.Scheme} {d n : Nat}
    {p : Schema.Program} {t : Packet}
    (ok : Generated.Groups.Replay.verify bs u d n = some (p,t))
    (i : Nat) (args : List Raw.Full.Value) (b : Raw.Budget) (k : Nat) (input : Calls.Oracle) :
    Calls.streamedEntry bs i args b k input = Calls.enter p i args b k input := by
  have checked := (Generated.Groups.Replay.verified.mp ok).1
  have decoded := (Generated.Groups.accepted.mp (Generated.Groups.inspected.mp checked).1).1
  rw [Calls.streamedEntry,Goal.Subset.readExact,decoded]

theorem ready (b : Bool) : Static.Admissible (program "1") (branch "1") [bit b] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    cases i with
    | zero => cases here; cases decl; rfl
    | succ _ => simp at here
  · simp [Value.live,Value.every,filled,bit]
  · simp [Value.owners,Kind.owns,bit]

theorem precondition [Meaning] (b : Bool) : Requires (program "1") (branch "1") [bit b] := by
  constructor
  · intro i v d t here decl slice
    cases i with
    | zero => cases decl; contradiction
    | succ _ => simp at here
  intro c mem
  contradiction

theorem concreteByte {v : Raw.Full.Value} {n : Int}
    (ty : fits (program "1") false 64 (.Int .U8) v = true)
    (eq : image v = .int n) : v = Full.number n .U8 := by
  cases v with
  | node kind xs =>
    cases kind <;> cases xs <;> try contradiction
    case box.cons _ _ rest => cases rest <;> contradiction
    case some.cons _ rest => cases rest <;> contradiction
    case number.nil x t =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ty
      obtain ⟨rfl,_⟩ := ty
      have same : x = n := by simpa [image,label,Image.int,Image.num] using congrArg Image.num eq
      rw [same]
      rfl

theorem executes (b : Bool) (input : Calls.Oracle) :
    ∃ depth steps, ∀ budget : Raw.Budget, depth ≤ budget.depth → steps ≤ budget.steps →
    ∀ k, 10 * budget.steps + 4 ≤ k →
    ∃ out, Calls.streamedEntry (core "1") 0 [bit b] budget k input = .success out ∧
      out.value = Full.number (digit b) .U8 ∧
      Calls.Ensures (program "1") 0 [bit b] budget k out input ∧
      ∀ codes seed, Scheduled (program "1") 0 budget codes seed out ∧
        Cooperative.Network.Typed.Delivered (program "1") 0 [bit b] budget k input codes seed out := by
  letI : Meaning := Groups.model (program "1") scheme
  have eqs := (Generated.Groups.Replay.source checked).2.2.1
  have certified := Generated.Groups.Replay.entry checked (i := 0) (f := branch "1")
    rfl rfl (ready b) (precondition b) input
  obtain ⟨depth,steps,run⟩ := certified.2 rfl
  refine ⟨depth,steps,fun budget dep st k fuel => ?_⟩
  obtain ⟨out,hit,post,ens,sched⟩ := run budget dep st k fuel
  rw [read checked]
  refine ⟨out,hit,?_,ens,sched⟩
  obtain ⟨f,c,s,r,beg,_,_,_,_,_,ty,_⟩ := ens
  have idx : (program "1").fns[0]? = some f := beg.2.1
  have id : branch "1" = f := Option.some.inj idx
  subst f
  exact concreteByte ty (returned eqs post)

#print axioms read
#print axioms ready
#print axioms precondition
#print axioms concreteByte
#print axioms executes
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
