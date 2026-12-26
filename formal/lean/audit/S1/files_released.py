"""Prove the 16 Windows FILES statements and match their original release identities.

Usage from formal/lean/audit/S1 with the inputs of real_goals.py --suite windows-release
    python3 -B files_released.py --inputs RUN/inputs --reviewed WINDOWS --work NEW_DIR

The reviewed folder contains files.zip with the Ofuda and its evidence. This
is a direct Lean proof of each original question. Evidence identities are
checked, but these proofs do not replay the native checker, regenerate the
questions from executable Core, or establish provider or file-system behavior.
"""
import argparse
import json
from pathlib import Path
from zipfile import ZipFile

import data_cert as cert
import gate
import real_goals as real

HERE = Path(__file__).resolve().parent
MODULES = ("FilesKernel", "FilesReleased", "FilesControls")
NAMESPACE = "Makoto.S1.Files."
TARGETS = ("nonzero", "count", "nonpositive", "envLower", "returnedLength", "readFrame",
           "fromReply", "readIff", "possible", "Controls.alternatives", "Controls.outsideWindow",
           "Controls.refused")
# The compiler emits an empty definitions block for a program with no user
# types or spec functions. Preserve the final LF and separator of defs.rs.
DEFS = ("import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\n"
        "noncomputable section\n\nend\nend MakotoPkg\n")
CORE = "sha256:80db07446265555fe73c7aebebf392cce60468c464c865bdd4500dcefbb9ea6f"
BASE = "sha256:44370ace6e2ca07132e680e2fa09aae6b1f4fb7a496178ef724056ccf22e4df2"
# Rules 2 also use the list splice from Makoto.V2, separately from the prelude.
V2 = "c607d11c26659df95f7cbd72aae1b5bd068abb68c6ad996ea3d169d3ab27ce79"
GOALS = (
    ("expected", "main::expected#s1.postcondition.1"),
    ("temporary", "main::files#s2.assert.1"),
    ("writeStatus", "main::files#s10.assert.1"),
    ("readStatus", "main::files#s13.assert.1"),
    ("firstIndex", "main::files#s14.spec_wf.1"),
    ("lastIndex", "main::files#s14.spec_wf.2"),
    ("protectedBytes", "main::files#s14.assert.1"),
    ("closeStatus", "main::files#s17.assert.1"),
    ("middleIndex", "main::files#s28.bounds.1"),
    ("argumentSize", "main::main#s3.assert.1"),
    ("environmentSize", "main::main#s10.assert.1"),
    ("sleepStatus", "main::main#s25.assert.1"),
    ("byte37", "main::@example1#d.example.1"),
    ("expected37", "main::@example1#d.example.2"),
    ("byte7", "main::@example2#d.example.1"),
    ("unexpected7", "main::@example2#d.example.2"),
)


def sources():
    modules = gate.sources(("HostBuffers",))
    for name in MODULES:
        modules[name] = (HERE / (name + ".lean")).read_text(encoding="utf-8")
    return modules


def inputs(args):
    doc = json.loads(real.released_bytes("files", args), object_pairs_hook=real.unique)
    with ZipFile(args.reviewed / "files.zip") as bundle:
        evidence = {}
        for row in doc["obligations"]:
            key = cert.identity.file_key(row["evidence"])
            member = "files.evidence/" + key
            real.require(bundle.namelist().count(member) == 1, f"missing or ambiguous {member}")
            evidence[key] = bundle.read(member)
    return (args.inputs / "files.json").read_bytes(), real.read(args.inputs / "files.ukehi"), doc, evidence


def statements(text):
    result = []
    for name, goal in GOALS:
        start = f"\ntheorem {name} :\n"
        real.require(text.count(start) == 1, f"missing or repeated {name}")
        statement, end, _ = text.split(start)[1].partition(" := by\n")
        real.require(end, f"missing proof for {name}")
        result.append((goal, statement))
    return result


def bind(modules, core, observed, doc, evidence):
    real.release("files", observed, doc)
    real.require(observed["name"] == "files" and type(observed["rules"]) is int and
                 observed["core"] == cert.identity.tagged("core", core) == CORE and
                 observed["prelude"] == cert.identity.tagged("prelude", modules["Makoto.Prelude"].encode()) and
                 real.sha(modules["Makoto.V2"].encode()) == V2 and doc["base"] == BASE,
                 "wrong FILES program, prelude, rules library or base")
    p = json.loads(core, object_pairs_hook=real.unique)
    real.require(p["types"] == [] and p["spec_fns"] == [], "expected empty FILES definitions")
    for row, (_, goal) in zip(observed["goals"], GOALS, strict=True):
        kind = "example" if "@example" in goal else "function"
        real.require((row["id"], row["item"], row["kind"], row["class"]) ==
                     (goal, goal.split("#")[0], kind, goal.split(".")[-2]), f"unexpected row for {goal}")
    real.require(all(row["axioms"] == [] and row["depends_on"] == [] for row in doc["obligations"]),
                 "nonempty FILES proof dependencies")
    original = statements(modules["FilesReleased"])
    total = cert.identity.check(doc, dict(definitions=DEFS, statements=original), evidence.__getitem__)
    real.require(total == len(GOALS), "incomplete FILES replay")
    return original


def controls(modules, files):
    core, rows, doc, evidence = files
    first = next(iter(evidence))
    changes = [
        (modules, core + b"\n", rows, doc, evidence),
        (modules, core, {**rows, "rules": 1}, doc, evidence),
        (modules, core, {**rows, "goals": rows["goals"][::-1]}, doc, evidence),
        (modules, core, rows, {**doc, "assumptions": ["extra"]}, evidence),
        (modules, core, rows, {**doc, "base": CORE}, evidence),
        (modules, core, rows, {**doc, "obligations": doc["obligations"][:-1]}, evidence),
        (modules, core, rows, doc, {**evidence, first: evidence[first] + b" "}),
        ({**modules, "Makoto.V2": modules["Makoto.V2"] + "\n"}, *files),
        ({**modules, "Makoto.Prelude": modules["Makoto.Prelude"] + "\n"}, *files),
    ]
    text = modules["FilesReleased"]
    for _, typ in statements(text):
        marker = typ + " := by\n"
        real.require(text.count(marker) == 1, "ambiguous FILES statement")
        other = text.replace(marker, typ + " ∧ False := by\n")
        changes.append(({**modules, "FilesReleased": other}, *files))
    for case in changes:
        try:
            bind(*case)
        except ValueError:
            continue
        raise ValueError("accepted changed FILES inputs")
    return len(changes)


def audit(original):
    targets = [NAMESPACE + t for t in TARGETS]
    released = [NAMESPACE + "Released." + name for name, _ in GOALS]
    text = cert.machine.scalar.verified.theorem_audit(MODULES, targets + released,
                                                     ["FilesReleased", "FilesControls"])
    # Re-elaborate each digest input as an independent type ascription.
    for name, (_, typ) in zip(released, original, strict=True):
        text += f"\nexample :\n{typ} := {name}\n"
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True, help="files.json and files.ukehi")
    parser.add_argument("--reviewed", type=Path, required=True, help="folder containing files.zip")
    parser.add_argument("--work", type=Path, required=True, help="new Lean proof directory")
    args = parser.parse_args()
    check(args)


def check(args):
    modules = sources()
    files = inputs(args)
    original = bind(modules, *files)
    refused = controls(modules, files)
    tree = args.work.resolve()
    tree.mkdir(parents=True)
    cert.machine.replay(tree, modules, 2)
    result = cert.machine.execute(tree, ["--stdin"], audit(original))
    real.require(modules == sources() and files == inputs(args), "FILES inputs changed")
    print(*result, sep="\n")
    print(f"FILES proved all {len(original)} original statements, including 8 files and 3 main questions.")
    print(f"Matched the ordered goals, evidence and base {BASE}. Rejected {refused} changes.")
    return [key for key, _ in original]


if __name__ == "__main__":
    main()
