import HostTypedSearchDemand
import HostTypedSearchEmit
import HostTypedWeightedSource

/-! Retrieve branch-local requirements and the actual hypotheses of
    each public claim. Generate in the same order they occur in the
    program and packet. Unsupported targets receive no added steps. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def branch (p : Schema.Program) (t : Table) (d limit : Nat) (g : SpecFn) (b : Bool) :
    Weighted.Steps :=
  let fs := coordinates g.params.length b
  let facts := (requirements d g fs).getD []
  let goals := (demands p t d (supplied g fs) d g.body).map Prod.snd
  build limit (axis :: facts) (goals.getD [])

def body (p : Schema.Program) (t : Table) (d limit : Nat) (g : SpecFn) :
    Weighted.Derivation :=
  let fs := basis g.params.length
  let facts := (requirements d g fs).getD []
  ⟨build limit facts (fs.take 1),branch p t d limit g false,branch p t d limit g true⟩

def query (p : Schema.Program) (t : Table) (d limit : Nat)
    (vs : List Var) (hs : List Term) (q : Term) : Weighted.Steps :=
  let facts := learn (expression p t d [] vs d) hs
  let goals := rows (expression p t d facts vs d) q
  build limit facts (goals.getD [])

def claim (p : Schema.Program) (t : Table) (d limit : Nat) : Ukehi.Claim → Weighted.Steps
  | .obligation g => query p t d limit g.binders g.hyps g.claim
  | .example q => query p t d limit [] [] q

def table (p : Schema.Program) (d : Nat) : Nat → List SpecFn → Option Table
  | _,[] => some []
  | i,g::gs => do return (← fit p d i g.params.length) :: (← table p d (i+1) gs)

variable {p : Schema.Program} {t : Table} {d i limit : Nat} {g : SpecFn}

theorem index {gs : List SpecFn} {first : Nat} (pass : table p d first gs = some t)
    (atFn : gs[i]? = some g) :
    ∃ f, t[i]? = some f ∧ fit p d (first+i) g.params.length = some f := by
  induction gs generalizing first i t with
  | nil => contradiction
  | cons a rest ih =>
    simp only [table,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at pass
    obtain ⟨f,hit,tail,next,rfl⟩ := pass
    cases i with
    | zero => cases atFn; exact ⟨f,rfl,hit⟩
    | succ j =>
      rw [show first+j.succ = first+1+j by omega]
      exact ih next atFn

theorem branchBound {b : Bool} {facts qs : Rows} {predicted : Form}
    (source : requirements d g (coordinates g.params.length b) = some facts)
    (trace : demands p t d (supplied g (coordinates g.params.length b)) d g.body =
      some (predicted,qs)) :
    (branch p t d limit g b).length ≤ qs.length * (limit+1) := by
  simpa only [branch,source,trace,Option.map_some,Option.getD_some] using
    cost limit (axis::facts) qs

theorem branchCorrect {b : Bool} {facts qs result : Rows} {predicted f : Form}
    (source : requirements d g (coordinates g.params.length b) = some facts)
    (trace : demands p t d (supplied g (coordinates g.params.length b)) d g.body =
      some (predicted,qs))
    (cuts : Weighted.extend (axis :: facts) (branch p t d limit g b) = some result)
    (met : implies result qs = true)
    (same : Form.equal (f.apply (coordinates g.params.length b)) predicted = true) :
    Weighted.checkBody p t d g f (body p t d limit g) b = true := by
  have arm : (body p t d limit g).arm b = branch p t d limit g b := by cases b <;> rfl
  simp only [Weighted.checkBody,source,arm,cuts,Option.any_some,aligned d trace met,same]

#print axioms index
#print axioms branchBound
#print axioms branchCorrect
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
