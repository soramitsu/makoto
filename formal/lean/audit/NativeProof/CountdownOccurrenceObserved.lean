-- Generated from the emitted recursive definition by countdown_occurrences.py.
import audit.NativeProof.CountdownArguments
namespace NativeProof.CountdownOccurrences.Observed
open CountdownEmitted CountdownGuardKeys Descent

def own : Name := ⟨"model","count"⟩
def integerAt (formal : Nat) : Types := fun i => if i=formal then some .integer else none

def originalFormal : Nat := 5
def originalKeys : List CountdownArguments.Key := [.symbol (.var 5),.symbol (.integer (0)),.symbol (.compare .ge 0 1),.symbol (.integer (1)),.symbol (.compare .lt 0 3),.symbol (.integer (2)),.step .subtract 0 5,.symbol (.other),.step .subtract 0 3,.symbol (.other),.symbol (.other),.symbol (.other)]
def originalCalls : List (Call × List Triple × RawGround.Raw) :=
  [((.scalar 0 6),[(.le,1,0),(.lt,0,3)],(.infixOp .sub (.var 5) (.int (2)))),
    ((.scalar 0 8),[(.le,1,0),(.le,3,0)],(.infixOp .sub (.var 5) (.int (1))))]
def nodes : Nodes := [.var 5,.integer (0),.compare .ge 0 1,.integer (1),.compare .lt 0 3,.integer (2),.other,.other,.other,.other,.other,.other]
def term : Input := (.cond .dite (.compare .ge 0 1) (.infixE (.leaf .variable) (.leaf .integer)) (.cond .dite (.compare .lt 0 3) (.infixE (.leaf .variable) (.leaf .integer)) (.app (.scalar 0 6) (.specFn own) [(.infixE (.leaf .variable) (.leaf .integer))]) (.app (.scalar 0 8) (.specFn own) [(.infixE (.leaf .variable) (.leaf .integer))])) (.leaf .integer))
def log : List Event :=
  [.guard 2 (.infixOp .ge (.var 5) (.int (0))),
    .guard 4 (.infixOp .lt (.var 5) (.int (1))),
    .site (.scalar 0 6) [(.le,1,0),(.lt,0,3)],
    .site (.scalar 0 8) [(.le,1,0),(.le,3,0)]]
def dividingFormal : Nat := 12
def dividingKeys : List CountdownArguments.Key := [.symbol (.var 12),.symbol (.integer (0)),.symbol (.compare .ge 0 1),.symbol (.integer (1)),.symbol (.compare .lt 0 3),.symbol (.integer (2)),.step .subtract 0 5,.symbol (.other),.step .divide 0 5,.symbol (.other),.symbol (.other),.symbol (.other)]
def dividingCalls : List (Call × List Triple × RawGround.Raw) :=
  [((.scalar 0 6),[(.le,1,0),(.lt,0,3)],(.infixOp .sub (.var 12) (.int (2)))),
    ((.scalar 0 8),[(.le,1,0),(.le,3,0)],(.infixOp .div (.var 12) (.int (2))))]
def editedRefused : Bool := true

def types := integerAt originalFormal

def run (xs : List Event) := replay types nodes own 32 [] term xs

theorem complete_example :
    (run log).isSome ∧ (allSites log).length = 2 ∧ editedRefused = true := by decide

private def selected (n : Int) :=
  match run log with
  | none => []
  | some out => active (fun i => if i=originalFormal then some (.z n) else none) out.2.result

private def signatures (sites : List (Call × List Triple)) := sites.map fun (c,fs) =>
  match c with | .scalar old next => some (old,next,fs) | _ => none

theorem selected_branches :
    (selected (-1)).isEmpty ∧ signatures (selected 0) = signatures ((allSites log).take 1) ∧
    signatures (selected 3) = signatures ((allSites log).drop 1) := ⟨rfl,rfl,rfl⟩

theorem replay_refusals :
    (run (log.drop 1)).isNone ∧ (run (log ++ log)).isNone ∧
    (run log.reverse).isNone ∧ (run (log.map fun
      | .site c _ => .site c [] | e => e)).isNone := by decide

private def check (keys : List CountdownArguments.Key) (formal : Nat)
    (calls : List (Call × List Triple × RawGround.Raw)) :=
  calls.map fun (c,facts,arg) => CountdownArguments.matchArgument (integerAt formal) keys formal facts c arg

theorem matched_arguments :
    CountdownArguments.guards originalKeys = nodes ∧
    originalCalls.map (fun (c,facts,_) => (c,facts)) = allSites log ∧
    check originalKeys originalFormal originalCalls = [some (.subtract,2),some (.subtract,1)] ∧
    check dividingKeys dividingFormal dividingCalls = [some (.subtract,2),some (.divide,2)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem refused_arguments :
    check originalKeys originalFormal (originalCalls.zipWith (fun (c,fs,_) other => (c,fs,other.2.2))
      originalCalls.reverse) = [none,none] ∧
    check originalKeys originalFormal (originalCalls.map (fun (c,_,arg) => (c,[],arg))) = [none,none] ∧
    check originalKeys (originalFormal+1) originalCalls = [none,none] ∧
    check (originalKeys.map fun | .step op a b => .step op b a | k => k)
      originalFormal originalCalls = [none,none] ∧
    check dividingKeys dividingFormal (dividingCalls.map (fun (c,fs,arg) => (c,fs.take 1,arg))) =
      [some (.subtract,2),none] ∧
    check dividingKeys dividingFormal (dividingCalls.map fun (c,fs,arg) =>
      (c,fs,match arg with | .infixOp .div a _ => .infixOp .div a (.int 1) | x => x)) =
      [some (.subtract,2),none] ∧
    check (dividingKeys.map fun | .symbol (.integer 2) => .symbol (.integer 1) | k => k)
      dividingFormal ((dividingCalls.drop 1).map fun (c,fs,arg) =>
        (c,fs,match arg with | .infixOp .div a _ => .infixOp .div a (.int 1) | x => x)) = [none] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end NativeProof.CountdownOccurrences.Observed
