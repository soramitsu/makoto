"""Check packaged memory projection evidence and exercise its rejection paths.

This compares source and report bytes. It does not invoke Lean.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import memory_calls as replay
else:
    import memory_calls as replay


def expect(label, reason, test):
    try:
        test()
    except ValueError as error:
        replay.check(reason in str(error), "wrong rejection for "+label+": "+str(error))
        print(f"Rejected {label} ({error})")
        return
    raise ValueError("accepted changed input "+label)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True, help="prior correspondence directory")
    p.add_argument("--memory", type=Path, required=True, help="memory extension evidence directory")
    args = p.parse_args()
    _, deps = replay.dependencies(args.archive)
    raw = replay.read(args.memory/"memory-calls.json", 1 << 20, "bad memory extension")
    files = replay.extension(raw, deps)
    evidence = replay.read(args.memory/"memory-reports.json", 1 << 20, "bad memory reports")
    replay.check(replay.digest(evidence) == replay.REPORTS, "different extension reports")
    reports = json.loads(evidence)
    count = replay.verify(reports)
    print(f"Authenticated {len(deps | files)} source modules and {count} extension axiom reports.")

    def replace(table, key, before, after):
        value = table[key].replace(before, after, 1)
        replay.check(value != table[key], "missing mutation target "+key)
        return table | {key: value}

    expect("trailing byte", "different memory extension", lambda: replay.extension(raw+b" ", deps))
    edits = (("outer address", "MemoryCallsObserved", "(.plus", "(.add"),
             ("inner width", "MemoryCallsPartRows", "⟨0,1,true,false⟩", "⟨0,8,true,false⟩"),
             ("offset slice", "MemoryCallsOffsets", "(0,61,3)", "(0,60,3)"))
    for label, key, old, new in edits:
        bad = replay.canonical(replace(files, key, old, new))
        expect(label, "different memory extension", lambda: replay.extension(bad, deps))
    expect("module overlap", "shadowed prior proof",
           lambda: replay.extension(raw, deps | {"MemoryCalls": "import Std\n"}))
    incomplete = {k: v for k, v in deps.items() if k != "ConditionCoverage"}
    expect("missing import", "missing trajectory module", lambda: replay.extension(raw, incomplete))
    with TemporaryDirectory(prefix="memory-control-") as tmp:
        folder = Path(tmp)
        (folder/"ConditionCoverage.lean").write_text("import Std\n")
        expect("stale cached source", "different cached source", lambda: replay.compare_sources(
            {"ConditionCoverage": deps["ConditionCoverage"]}, folder))
        (folder/"ConditionCoverage.lean").write_text(deps["ConditionCoverage"], encoding="utf-8")
        expect("missing object", "missing object", lambda: replay.compare_sources(
            {"ConditionCoverage": deps["ConditionCoverage"]}, folder))
    key = "MemoryCallsRun"
    missing = {k: v for k, v in reports.items() if k != key}
    expect("missing report", "incomplete extension reports", lambda: replay.verify(missing))
    expect("missing statement", "missing theorem",
           lambda: replay.verify(replace(reports, key, ".retail'", ".changed'")))
    expect("added axiom", "unexpected dependency",
           lambda: replay.verify(replace(reports, key, "Quot.sound", "sorryAx")))
    expect("warning", "unexpected Lean output",
           lambda: replay.verify(reports | {key: reports[key]+"warning: extra output\n"}))
    print("All 12 evidence controls passed. No Lean invocation.")


if __name__ == "__main__":
    main()
