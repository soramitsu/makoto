import DataStreamReturn
import DataStreamContracts

/-! The direct obligation for a successful read is guarded by the
    corresponding switch test. The other branch must establish the
    contract for the byte it constructs. Both branches are checked. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

open Demo
open Source (tag integer cmp withPost alwaysSome)

def ret (i k : Nat) : Stmt := ⟨.Return (some (.Copy k)),i,location⟩

def fallback (i k : Nat) : Block :=
  [⟨.Let k (.Some (.Const (.Int "255" .U8))),i,location⟩,ret (i+1) k]

def testByte (i k : Nat) (no : Block) : Block :=
  [Demo.call i k,
   ⟨.Switch (.Copy k) [⟨.Some none,[ret (i+2) k]⟩,⟨.None,no⟩],i+1,location⟩]

/-- If the read succeeds, return that byte. At EOF retry on the
    remaining branches. The control edit removes the final default,
    allowing the last unsuccessful read to escape. -/
def readerTree (n : Nat) (ok : Bool) : Schema.Program :=
  let finish := if ok then fallback (3*n) n else [ret (3*n) (n-1)]
  let body := (List.range n).foldr (fun i s => testByte (3*i) i s) finish
  withPost { reader (n+1) [] 0 with body := some body } alwaysSome

def answers (bs : List UInt8) :=
  (inspect bs).map fun (p,t) => (p,(published t).map proves)

theorem responses {bs : List UInt8} {p : Schema.Program} {xs : List Bool}
    (ok : answers bs = some (p,xs)) :
    ∃ t, inspect bs = some (p,t) ∧ (published t).map proves = xs := by
  simp only [answers,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,run,rfl,eq⟩ := ok
  exact ⟨_,run,eq⟩

theorem suppliedTree :
    answers (bytes (readerTree 1 true)) = some (readerTree 1 true,[true,true]) := by
  have read : Subset.readCore (bytes (readerTree 1 true)) = some (readerTree 1 true) := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,by evaluate⟩
  unfold answers inspect
  rw [read]
  cbv

theorem accepted : ∃ t, total (bytes (readerTree 1 true)) = some (readerTree 1 true,1,t) ∧
    (published t).length = 2 ∧ Generated.AllGoals (readerTree 1 true) t ∧
    Source.Packages (readerTree 1 true) := by
  obtain ⟨t,run,map⟩ := responses suppliedTree
  have every : (published t).all proves = true := by
    rw [List.all_eq_true]
    intro x mem
    have h := List.mem_map_of_mem (f := proves) mem
    simpa [map] using h
  have good : verify (bytes (readerTree 1 true)) = some (readerTree 1 true,t) := by
    rw [verify,run]
    simp [every,guard,-List.all_eq_true]
  have checked : total (bytes (readerTree 1 true)) = some (readerTree 1 true,1,t) := by
    rw [total,good]
    cbv
  have result := delivered checked
  exact ⟨t,checked,by simpa using congrArg List.length map,result.2.1,result.2.2.1⟩

theorem missingDefault :
    answers (bytes (readerTree 1 false)) = some (readerTree 1 false,[true,false]) := by
  have read : Subset.readCore (bytes (readerTree 1 false)) = some (readerTree 1 false) := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,by evaluate⟩
  unfold answers inspect
  rw [read]
  cbv

def leaked : Calls.Result → Bool
  | .success out => match out.value with
    | .node .none [] => true
    | _ => false
  | _ => false

theorem escaped :
    leaked (Calls.enter (readerTree 1 false) 1 [] ⟨8,2⟩ 32 (fun _ => none)) = true := by
  cbv

#print axioms responses
#print axioms suppliedTree
#print axioms accepted
#print axioms missingDefault
#print axioms escaped
end Makoto.S1.Raw.Full.Calls.Series.Control
