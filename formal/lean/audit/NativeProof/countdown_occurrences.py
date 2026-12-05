"""Replay emitted countdown guard and recursive-call occurrences in source order."""
import argparse
from pathlib import Path

from countdown_guard_keys import compiled

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE / "CountdownOccurrenceObserved.lean"


def observed(root):
    source = (root / "crates/ukehi/src/countdown/descent.rs").read_text()
    for point, observe in [
        ("let guard = self.walk(c, depth)?;", "record_guard(self, c, guard);"),
        ("self.descent(&keys)?;", "record_site(self, &keys, args);"),
    ]:
        if source.count(point) != 1:
            raise ValueError(f"expected one countdown observation point for {point}")
        source = source.replace(point, f"{point}\n{observe}" if "guard" in point else f"{observe}\n{point}")
    harness = "\n".join((HERE / f).read_text() for f in ["countdown_guard_keys.rs", "countdown_occurrences.rs"])
    data = compiled(root, source, harness, "occurrence_observations", canonical=True)
    return """-- Generated from the emitted recursive definition by countdown_occurrences.py.
import audit.NativeProof.CountdownArguments
namespace NativeProof.CountdownOccurrences.Observed
open CountdownEmitted CountdownGuardKeys Descent

def own : Name := ⟨"model","count"⟩
def integerAt (formal : Nat) : Types := fun i => if i=formal then some .integer else none

""" + data + """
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
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = observed(ROOT)
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise SystemExit("The emitted countdown occurrence log or edited declaration result changed")
    print("Compared the admitted two-call recursive declaration, both branch scopes, exact raw recursive arguments, the division variant, and the nondecreasing edit.")


if __name__ == "__main__":
    main()
