"""Compare DataGoalGen with production Ukehi on the acceptance and Windows binaries.

This is a differential check, not a validity proof or a certificate verifier.
Both observers run on the same canonical Core bytes. A function contributes
only if Lean produces its complete list. With --declarations, every example,
lemma and specification function must also produce its complete list.
"""

import argparse
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from zipfile import ZipFile

import data_goal

HERE, ROOT = data_goal.HERE, data_goal.ROOT
ACCEPTANCE = ("mask", "divrem", "search", "transfer", "codec", "fill", "ledger")
WINDOWS = (*ACCEPTANCE, "octet", "pair", "workspace")
PROVIDER = ("crypto", "tls")
SERVICES = ("gate", "files", "echo", *PROVIDER)
LIBRARIES = ("sha2", "norito")
SUITES = {"acceptance": ACCEPTANCE, "windows": WINDOWS, "windows-reader": (*WINDOWS, "escape"),
          "windows-services": SERVICES, "windows-release": (*WINDOWS, *SERVICES),
          "libraries": LIBRARIES, "archive": (*ACCEPTANCE, *LIBRARIES)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate JSON field")
    return fields


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def library_pins(directory):
    """Check all three linked source trees, including the release patch to SHA-2."""
    root = ROOT / "libraries"
    helpers = runpy.run_path(str(root / "checkout.py"))
    pins = helpers["load_export_sources"](root)
    patches = helpers["release_patches"](root, pins)
    names = (*LIBRARIES, "simdutf8")
    expected = {name: patches.get(name, pins[name])["sha256"] for name in names}
    require(helpers["exported_digests"](directory, names) == expected, "wrong Norito release closure")
    return expected


def service_sources(folder):
    """Prepare the exact fixtures used for Windows service and provider releases."""
    scripts = ROOT / "scripts"
    original = sys.path.copy()
    try:
        sys.path.insert(0, str(scripts))
        setup = runpy.run_path(str(scripts / "check-windows-services.py"))
        setup["prepare"](folder)
    finally:
        sys.path[:] = original
    # Path.write_text in the Windows recipe writes CRLF just for this
    # generated body. Its byte offsets are part of the canonical Core.
    body = folder / "files/src/main.mkt"
    body.write_text(body.read_text(encoding="utf-8"), encoding="utf-8", newline="\r\n")
    for name in PROVIDER:
        shutil.copytree(scripts / "windows-crypto" / name, folder / name,
                        ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))


def core(name, args):
    if args.cores:
        return (args.cores / (name + ".json")).read_bytes()
    if name in LIBRARIES:
        base = args.libraries.resolve()
    elif name in SERVICES:
        base = args.work.resolve() / "services"
    else:
        base = ROOT / "examples" if name in ACCEPTANCE else ROOT / "formal/native/windows/fixtures"
    package = base / name
    return subprocess.check_output([args.makotoc.resolve(), "emit-core", package], cwd=package,
                                   env=dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off", PATH=""),
                                   stdin=subprocess.DEVNULL).removesuffix(b"\n")


def fragment(file, start, stop):
    text = (HERE / file).read_text(encoding="utf-8")
    require(text.count(start) == text.count(stop) == 1, f"changed printer boundaries in {file}")
    return text[text.index(start):text.index(stop, text.index(start))]


def rust(work, paths, jobs, declarations, *, statements=False):
    tree = work / "source"
    data_goal.prepare(tree)
    examples = tree / "crates/ukehi/examples"
    shutil.copyfile(HERE / "real_goals.rs", examples / "real_goals.rs")
    printer = fragment("data_goal.rs", "fn carrier(", "fn check(")
    (examples / "real_goals_printer.inc").write_text(printer, encoding="utf-8")
    flags = ["--declarations"] if declarations else []
    if statements:
        flags.append("--statements")
    flags.extend(p for p in paths if p.stem not in SERVICES)
    if any(p.stem in SERVICES for p in paths):
        flags.append("--rules-2")
        flags.extend(p for p in paths if p.stem in SERVICES)
    subprocess.run(["cargo", "run", "-q", "--locked", "--offline", "-j", str(jobs),
                    "-p", "ukehi", "--example", "real_goals", "--", *flags],
                   cwd=tree, env=dict(os.environ, CARGO_TARGET_DIR=str(tree / "target")), check=True)
    inputs = [examples / name for name in ("real_goals.rs", "real_goals_printer.inc")]
    inputs.extend([tree / "Cargo.toml", tree / "Cargo.lock", tree / data_goal.PRELUDE, tree / data_goal.LISTS])
    for crate in ("ukehi", "makoto-base", "makoto-core", "makoto-validate", "makoto-interp"):
        directory = tree / "crates" / crate
        inputs.append(directory / "Cargo.toml")
        inputs.extend((directory / "src").rglob("*.rs"))
    return {path.relative_to(tree).as_posix(): sha(path.read_bytes()) for path in inputs}


SCALAR_HOST_PROOFS = ("HostScalarInputs", "HostScalarShape", "HostScalarState", "HostScalarStep", "HostScalarWP")
BUFFER_HOST_PROOFS = (
    "HostBufferInputs", "HostBufferFacts", "HostBufferShape", "HostBufferLow", "HostBufferState",
    "HostBufferStep", "HostBufferWP", "HostFixedAgreement", "HostFixedInputs", "HostFixedFacts",
    "HostFixedShape", "HostFixedStep", "HostFixedWP", "HostFixedFollows", "HostSymbolicWP",
)


def host_sources():
    """Additional semantics used by the direct host comparison."""
    import gate
    pairs = ("StatsRefinement", "StatsRefinementTerms", "StatsConstructor", "StatsConstructorLogic",
             "StatsConstructorChecked", "StatsConstructorRun", "StatsConstructorVerdict",
             "StatsConstructorBridge", "StatsConstructorStack", "StatsConstructorPackage",
             "StatsConsumerBind", "StatsCounterSpec", "StatsCounterLoan", "StatsCounterAssertion",
             "PairQuestions", "PairQuestionFacts", "ThreadQuestions", "ThreadQuestionFacts",
             "ThreadConstructorFacts", "ThreadConstructorCases")
    names = ("HostOperands", "HostActual", "HostSite", "HostQuestionWindow", "HostQuestionFacts", "HostQuestionRange",
             "HostQuestionStatus", "HostQuestionFixed", "HostQuestionFixedFacts", "HostQuestions",
             "HostQuestionRangeState", "HostQuestionRangeStep", "HostQuestionRangeLoan", "HostQuestionRangeUse",
             "HostQuestionSound", "HostQuestionChecks", "HostRequest", "HostRequestProof", "HostArgList",
             "HostWrite", "HostWriteTyped", "HostStep", "HostEngine", "HostWP", *SCALAR_HOST_PROOFS, *BUFFER_HOST_PROOFS)
    return {**gate.sources(["HostDispatch"]),
            **{name: (HERE / (name + ".lean")).read_text(encoding="utf-8") for name in (*names, *pairs)}}


def lean(work, paths, jobs, cache, declarations, *, host_questions=False):
    tree = work / "lean"
    tree.mkdir()
    version = (ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    require(subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"),
            f"expected Lean {version}")
    # The ordinary printer rejects all function slots beyond the Core table.
    module = "HostQuestionFixed\nimport ThreadQuestionFacts" if host_questions else "DataGoalGen"
    printer = (f"import {module}\n" +
               "open Makoto.S1.Schema Makoto.S1.Raw Makoto.S1.Raw.Full Makoto.S1.Raw.Full.Goal\n" +
               fragment("DataGoalVM.lean", "private def spelled ", "private def functions ") +
               "def realExampleTerm (p : Program) (t : Term) := term p [] 100000 [] t\n")
    if host_questions:
        printer += """
private def taskBinder (f : Func) (x : Var) : String :=
  match x.role with
  | .logical i "@lock_in" => s!"lk{i}_in"
  | .logical i "@lock_out" => s!"lk{i}_out"
  | _ => spelled f x

def realGoalRows (p : Program) (f : Func) (gs : List Obligation) : List String :=
  labelled taskBinder HostQuestions.Fixed.symbol p f (gs.map fun g =>
    (if ThreadQuestions.lockDemand g then "refinement" else word g.cls,g))

def realPairRows (p : Program) (f : Func) : Option (List String) := do
  let rows ← PairQuestions.goals p f
  return labelled spelled (fun _ _ => none) p f (rows.map fun r =>
    (if r.refined then "refinement" else word r.goal.cls,r.goal))
"""
    else:
        printer += "def realGoalRows := shown\n"
        printer += "def realPairRows (_ : Program) (_ : Func) : Option (List String) := none\n"
    driver = (HERE / "RealGoals.lean").read_text(encoding="utf-8")
    generator = ("import HostFixedFollows\nimport HostSymbolicWP\nimport HostQuestionChecks\n"
                 "import HostQuestionRangeUse\nimport ThreadConstructorCases\n"
                 "def realQuestions := Makoto.S1.Raw.Full.HostQuestions.goals\n"
                 if host_questions else
                 "import DataGoalGen\ndef realQuestions := Makoto.S1.Raw.Full.Goal.goals\n")
    modules = {"RealGoalsPrinter": printer, "RealGoalsGenerator": generator, "RealGoals": driver}
    laws = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8")
            for name in ("DataLemmaLaw", "DataLemmaSum", "DataLemmaDigitsMath", "DataLemmaDigitsCore",
                         "DataLemmaDigits", "DataCountdown", "DataLawRoutes", "DataWorkspaceModel", "DataExampleGoals",
                         "DataLemmaQuestions", "DataSpecQuestions", "DataExampleTranscript")}
    base = {**data_goal.parents(), **data_goal.sources(), **laws}
    if host_questions:
        import data_package
        package = data_package.sources()
        for name in base.keys() & package.keys():
            require(base[name] == package[name], f"conflicting package sources for {name}")
        base.update(package)
    extra = host_sources() if host_questions else {}
    for name in base.keys() & extra.keys():
        require(base[name] == extra[name], f"conflicting sources for {name}")
    sources = data_goal.machine.closure({**base, **extra, **modules}, ["RealGoals"])
    if not cache:
        data_goal.machine.replay(tree, sources, jobs)
    elif host_questions:
        prior = {n: text for n, text in sources.items() if n in base}
        data_goal.machine.load_dependencies(tree, cache, prior)
        data_goal.machine.replay(tree, {n: text for n, text in sources.items() if n not in prior}, jobs)
    else:
        # Quick development runs may reuse explicitly trusted olean directories.
        # Require the source next to each selected object, even for overlays.
        for name, text in sources.items():
            if name in modules:
                (tree / (name + ".lean")).write_text(text, encoding="utf-8")
                continue
            rel = Path(*name.split(".")).with_suffix(".olean")
            obj = next((path / rel for path in cache if (path / rel).is_file()), None)
            require(obj and obj.with_suffix(".lean").read_text(encoding="utf-8") == text,
                    f"missing or stale cached module {name}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tree, *cache])), LEAN_NUM_THREADS="1")
    flags = ["-j1", "-s131072", "-M6800", "-DwarningAsError=true"]
    if cache and not host_questions:
        for module in ("RealGoalsPrinter", "RealGoalsGenerator"):
            subprocess.run(["lean", *flags, "-o", module + ".olean", module + ".lean"],
                           cwd=tree, env=env, check=True)
    if host_questions:
        check = data_goal.machine.scalar.verified.theorem_audit(
            ["DataGoalTerm", "DataGoalShape", "HostQuestionFacts", "HostQuestionRange",
             "HostQuestionStatus", "HostQuestionFixed", "HostQuestionFixedFacts", "HostQuestions",
             "HostQuestionRangeState", "HostQuestionRangeStep", "HostQuestionRangeLoan", "HostQuestionRangeUse",
             "HostQuestionSound", "HostQuestionChecks", *SCALAR_HOST_PROOFS,
             *BUFFER_HOST_PROOFS, "PairQuestions", "PairQuestionFacts",
             "ThreadQuestions", "ThreadQuestionFacts", "ThreadConstructorFacts", "ThreadConstructorCases"],
            ["Makoto.S1.Raw.Full.Goal.Term.valSplice",
             "Makoto.S1.Raw.Full.Goal.Term.valLoan",
             "Makoto.S1.Raw.Full.HostQuestions.rangeBounds",
             "Makoto.S1.Raw.Full.HostQuestions.loanValue",
             "Makoto.S1.Raw.Full.HostQuestions.windowSound",
             "Makoto.S1.Raw.Full.HostQuestions.expanded",
             "Makoto.S1.Raw.Full.HostQuestions.unchanged",
             "Makoto.S1.Raw.Full.HostQuestions.retains",
             "Makoto.S1.Raw.Full.HostQuestions.generated",
             "Makoto.S1.Raw.Full.HostQuestions.Status.exactRange",
             "Makoto.S1.Raw.Full.HostQuestions.Status.sound",
             "Makoto.S1.Raw.Full.HostQuestions.scalarSound",
             "Makoto.S1.Raw.Full.HostQuestions.scalarCount",
             "Makoto.S1.Raw.Full.HostQuestions.scalarShape",
             "Makoto.S1.Raw.Full.HostQuestions.scalarState",
             "Makoto.S1.Raw.Full.HostQuestions.scalarStep",
             "Makoto.S1.Raw.Full.HostQuestions.scalarPost",
             "Makoto.S1.Raw.Full.HostQuestions.scalarWP",
             "Makoto.S1.Raw.Full.HostQuestions.bufferArguments",
             "Makoto.S1.Raw.Full.HostQuestions.bufferLearned",
             "Makoto.S1.Raw.Full.HostQuestions.bufferShape",
             "Makoto.S1.Raw.Full.HostQuestions.bufferLowNext",
             "Makoto.S1.Raw.Full.HostQuestions.bufferState",
             "Makoto.S1.Raw.Full.HostQuestions.bufferStep",
             "Makoto.S1.Raw.Full.HostQuestions.bufferPost",
             "Makoto.S1.Raw.Full.HostQuestions.bufferWP",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.extendAgrees",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.extendOriginal",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.extendFollows",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.extendGrounded",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.extendCountdown",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.jointModel",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.tupleValue",
             "Makoto.S1.Raw.Full.HostQuestions.fixedShape",
             "Makoto.S1.Raw.Full.HostQuestions.fixedLearned",
             "Makoto.S1.Raw.Full.HostQuestions.fixedStep",
             "Makoto.S1.Raw.Full.HostQuestions.fixedPost",
             "Makoto.S1.Raw.Full.HostQuestions.fixedWP",
             "Makoto.S1.Raw.Full.HostQuestions.symbolicCases",
             "Makoto.S1.Raw.Full.HostQuestions.symbolicStep",
             "Makoto.S1.Raw.Full.HostQuestions.symbolicPost",
             "Makoto.S1.Raw.Full.HostQuestions.symbolicWP",
             "Makoto.S1.Raw.Full.HostQuestions.indexState",
             "Makoto.S1.Raw.Full.HostQuestions.rangeStep",
             "Makoto.S1.Raw.Full.HostQuestions.loanAfter",
             "Makoto.S1.Raw.Full.HostQuestions.rangeUse",
             "Makoto.S1.Raw.Full.ThreadQuestions.createdFrame",
             "Makoto.S1.Raw.Full.ThreadQuestions.createdFacts_iff",
             "Makoto.S1.Raw.Full.ThreadQuestions.created_iff",
             "Makoto.S1.Raw.Full.ThreadQuestions.createdCall",
             "Makoto.S1.Raw.Full.ThreadQuestions.Cases.accepted",
             "Makoto.S1.Raw.Full.ThreadQuestions.Cases.reversed",
             "Makoto.S1.Raw.Full.ThreadQuestions.Cases.wrongPost",
             "Makoto.S1.Raw.Full.ThreadQuestions.Cases.malformed",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.outside",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.named",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.expanded",
             "Makoto.S1.Raw.Full.HostQuestions.Fixed.generated",
             "Makoto.S1.Raw.Full.HostQuestions.fixedTuples",
             "Makoto.S1.Raw.Full.HostQuestions.supported",
             "Makoto.S1.Raw.Full.HostQuestions.controls",
             "Makoto.S1.Raw.Full.PairQuestions.matchesPost",
             "Makoto.S1.Raw.Full.PairQuestions.matchesAssertion",
             "Makoto.S1.Raw.Full.PairQuestions.demanded",
             "Makoto.S1.Raw.Full.ThreadQuestions.lockShape",
             "Makoto.S1.Raw.Full.ThreadQuestions.lockValid",
             "Makoto.S1.Raw.Full.ThreadQuestions.lockFrame",
             "Makoto.S1.Raw.Full.ThreadQuestions.spawnFrame"],
            ["HostQuestionChecks", "ThreadConstructorCases", "HostQuestionRangeUse", "HostSymbolicWP", "HostFixedFollows"])
        print(*data_goal.machine.execute(tree, ["--stdin"], check), sep="\n")
    extra = ["--declarations"] if declarations else []
    subprocess.run(["lean", *flags, "--run", "RealGoals.lean", *extra, *paths], cwd=tree, env=env, check=True)
    return {name: sha(text.encode()) for name, text in sorted(sources.items())}


def released_bytes(name, args):
    if args.reviewed:
        folder = args.provider if name in PROVIDER else args.reviewed
        with ZipFile(folder / (name + ".zip")) as archive:
            require(archive.namelist().count(name + ".ofuda") == 1, f"{name}: ambiguous or absent Ofuda")
            return archive.read(name + ".ofuda")
    directory = args.reader_inputs if name == "escape" else args.windows_inputs
    return (directory / (name + ".ofuda")).read_bytes()


def release(name, expected, doc):
    """Bind the complete ordered inventory, including items outside DataGoalGen."""
    toolchain = doc["toolchain"]
    require(doc["package"]["name"] == name and doc["package"]["kind"] == "bin" and
            doc["codegen"]["target"] in ("x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc") and
            doc["core"] == expected["core"] and doc["definitions"] == expected["definitions"] and
            toolchain["prelude"] == expected["prelude"] and type(toolchain["ukehi_rules"]) is int and
            toolchain["ukehi_rules"] == expected["rules"] == (2 if name in SERVICES else 1)
            and doc["assumptions"] == [],
            f"{name}: different Ofuda identity or rule version")

    def pairs(rows):
        return [(row["id"], row["class"], row["goal"]) for row in rows]

    require(pairs(doc["obligations"]) == pairs(expected["goals"]), f"{name}: different ordered Ofuda goals")


def compare_declarations(name, program, expected, actual):
    inventory = [(kind, item["name"]["module"] + "::" + item["name"]["name"])
                 for kind, field in (("spec_fn", "spec_fns"), ("lemma", "lemmas"), ("example", "examples"))
                 for item in program[field]]
    rows = actual["declarations"]
    require(isinstance(rows, list) and inventory == [(x["kind"], x["name"]) for x in rows]
            and len(set(inventory)) == len(inventory), f"{name}: inconsistent declaration inventory")
    goals = {key: [] for key in inventory}
    for g in expected["goals"]:
        if g["kind"] == "function":
            continue
        key = g["kind"], g["item"]
        require(key in goals and isinstance(g["text"], str) and "?" not in g["text"] and
                g["text"].startswith(g["id"][len(g["item"]):] + " "), f"{name}: invalid declaration {g['id']}")
        goals[key].append(g)
    matched = []
    for row, key in zip(rows, inventory, strict=True):
        want = goals[key]
        require(row["goals"] == [g["text"] for g in want],
                f"{name} {key}: refused declaration or changed obligation, see the two transcripts")
        matched.extend(g["id"] for g in want)
    return matched


def compare(name, raw, expected, actual, declarations=False):
    program = json.loads(raw, object_pairs_hook=unique)
    digest = "sha256:" + sha(b"makoto.core.v1\0" + raw)
    require(type(expected["rules"]) is int and expected["rules"] == (2 if name in SERVICES else 1),
            f"{name}: wrong enumeration rules")
    require(name == program["package"] == actual["name"] == expected["name"] and
            digest == expected["core"] and program["entry"] == actual["entry"] == expected["entry"],
            f"{name}: inconsistent Core or entry")
    bodies = [{"id": i, "name": f["name"]["module"] + "::" + f["name"]["name"]}
              for i, f in enumerate(program["fns"]) if f["body"] is not None]
    got = [{"id": row["id"], "name": row["name"]} for row in actual["bodies"]]
    require(bodies and bodies == expected["bodies"] == got and program["entry"] in [b["id"] for b in bodies],
            f"{name}: incomplete function inventory")
    by_item = {b["name"]: [] for b in bodies}
    require(len(by_item) == len(bodies), f"{name}: duplicate function")
    others = Counter()
    seen = set()
    for row in expected["goals"]:
        key, item = row["id"], row["item"]
        require(key not in seen and key.startswith(item + "#"), f"{name}: invalid obligation {key}")
        seen.add(key)
        if row["kind"] == "function":
            require(item in by_item and row["text"].startswith(key[len(item):] + " ") and "?" not in row["text"],
                    f"{name}: invalid Ukehi text {key}")
            by_item[item].append(row["text"])
        else:
            require(row["kind"] in ("spec_fn", "lemma", "example") and (declarations or row["text"] is None),
                    f"{name}: unexpected obligation kind at {key}")
            others[row["kind"]] += 1
    refused, static, matched, laws, checked = {}, [], [], {}, []
    for row in actual["bodies"]:
        item, lines = row["name"], row["goals"]
        if row["static"] is False:
            static.append(item)
        require(type(row["static"]) is bool, f"{item}: missing static verdict")
        extra, checks = row["lemma_laws"], row["law_checks"]
        if lines is None:
            require(extra is None and checks is None, f"{item}: inconsistent generation failure")
            refused[item] = len(by_item[item])
            continue
        require(isinstance(extra, list), f"{item}: missing lemma law inventory")
        require(isinstance(checks, list) and len(checks) == len(extra)
                and all(type(x) is bool for x in checks), f"{item}: incomplete lemma law checks")
        for text, recognized in zip(extra, checks, strict=True):
            require(isinstance(text, str) and re.fullmatch(r"#s[0-9]+\.lemma_law\.[1-9][0-9]* \[.+", text)
                    and "?" not in text, f"{item}: malformed lemma law")
            key = item + text.split(" ", 1)[0]
            require(key not in laws and key not in seen, f"{item}: duplicate lemma law")
            laws[key] = text
            if recognized:
                checked.append(key)
        want = by_item[item]
        if lines != want:
            first = next((i for i, (a, b) in enumerate(zip(lines, want)) if a != b), min(len(lines), len(want)))
            raise ValueError(f"{name} {item}: obligation {first + 1} differs, see the two transcripts")
        matched.extend(item + line.split(" ", 1)[0] for line in want)
    require(actual["accepted"] is (not static) and type(actual["layered"]) is bool
            and type(actual["modeled"]) is bool,
            f"{name}: inconsistent static verdict")
    require(len(matched) + sum(refused.values()) + sum(others.values()) == len(seen), f"{name}: incomplete accounting")
    classes = {row["id"]: row["class"] for row in expected["goals"]}
    side = compare_declarations(name, program, expected, actual) if declarations else []
    require(not declarations or len(side) == sum(others.values()), f"{name}: incomplete declaration accounting")
    return {
        "core": digest,
        "rules": expected["rules"],
        "bodies": len(bodies),
        "equal": len(bodies) - len(refused),
        "matched": len(matched),
        "declaration_ids": side,
        "compared": len(matched) + len(side),
        "matched_ids": matched,
        "by_class": dict(Counter(classes[key] for key in matched)),
        "refused": refused,
        "other": dict(others),
        "total": len(seen),
        "static_refused": static,
        "lemma_laws": laws,
        "additional": len(laws),
        "law_checks": checked,
        "recognized": len(checked),
        "accepted": actual["accepted"],
        "layered": actual["layered"],
        "modeled": actual["modeled"],
        "entry_run": actual["run"],
    }


def print_controls(work, transfer):
    """Mutate the real transfer report on the Lean side, outside the production validator."""
    paths = []
    for change in ("no-io", "not-literal", "wrong-slot"):
        program = read(transfer)
        report, = [f for f in program["fns"] if f["name"] == {"module": "main", "name": "report"}]
        calls = [s["kind"]["Call"] for s in report["body"] if "Call" in s["kind"]]
        targets = [program["fns"][call["callee"]["Fn"]]["name"] for call in calls[:2]]
        require(targets == [{"module": "@builtin", "name": n} for n in ("print_bool", "print_str")]
                and [slot["ty"] for slot in report["locals"][:2]] == ["Bool", {"Int": "U64"}]
                and report["effects"] == ["Io"] and calls[0]["args"] == [{"Value": {"Copy": 0}}]
                and calls[1]["args"] == [{"Value": {"Const": {"Bytes": [32]}}}], "unexpected report body")
        if change == "no-io":
            report["effects"] = []
        elif change == "not-literal":
            calls[1]["args"] = calls[0]["args"]
        else:
            calls[0]["args"] = [{"Value": {"Copy": 1}}]  # u64 where print_bool expects bool
        path = work / (change + ".json")
        path.write_bytes(json.dumps(program, sort_keys=True, separators=(",", ":")).encode())
        paths.append(path)
    return paths


def check_controls(paths, packages):
    if not paths:
        return []
    require(packages["transfer"]["accepted"] and "main::report" not in packages["transfer"]["refused"],
            "controls require the unmodified transfer program to pass")
    for path in paths:
        observation = read(Path(str(path) + ".lean-observation"))
        report, = [row for row in observation["bodies"] if row["name"] == "main::report"]
        require(observation["accepted"] is False and report["static"] is False and report["goals"] is None,
                f"accepted changed console call {path.stem}")
    return [path.stem for path in paths]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new folder for transcripts and report")
    parser.add_argument("--suite", choices=SUITES, default="windows")
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--cores", type=Path, help="canonical <package>.json Core files")
    inputs.add_argument("--makotoc", type=Path, help="compiler for fresh verified Core emission")
    parser.add_argument("--libraries", type=Path, help="pinned checkout.py --export-release norito directory")
    parser.add_argument("--windows-inputs", type=Path, help="also compare ordered Windows Ofuda identities")
    parser.add_argument("--reader-inputs", type=Path, help="separate escape Ofuda for windows-reader")
    parser.add_argument("--reviewed", type=Path, help="directory of reviewed Windows release zips for one target")
    parser.add_argument("--provider", type=Path, help="directory of Windows provider zips for the same target")
    parser.add_argument("--lean-cache", type=Path, action="append", default=[], help="trusted olean tree, overlay first")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--host-questions", action="store_true",
                        help="also compare host calls, byte ranges, counter refinements and projected task questions")
    parser.add_argument("--require-all", action="store_true", help="fail if any body was refused by goals")
    parser.add_argument("--declarations", action="store_true",
                        help="also require every specification, lemma and example transcript to match")
    parser.add_argument("--print-controls", action="store_true", help="require accepted transfer and three refusals")
    args = parser.parse_args()
    if bool(args.reader_inputs) != bool(args.windows_inputs and args.suite == "windows-reader"):
        parser.error("provide --reader-inputs exactly for --suite windows-reader with --windows-inputs")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    libraries = args.suite in ("libraries", "archive")
    if bool(args.libraries) != bool(libraries and args.makotoc):
        parser.error("use --libraries only and always for fresh emission of the library suites")
    services = args.suite in ("windows-services", "windows-release")
    if bool(args.reviewed) != bool(args.provider) or (args.reviewed and not services):
        parser.error("use --reviewed and --provider together for windows-services or windows-release")
    if args.windows_inputs and (libraries or services):
        parser.error("--windows-inputs requires a console suite")
    if args.print_controls and "transfer" not in SUITES[args.suite]:
        parser.error("--print-controls requires transfer")
    pins = library_pins(args.libraries.resolve()) if args.libraries else None
    work = args.work.resolve()
    work.mkdir()
    files = work / "inputs"
    files.mkdir()
    paths = {name: files / (name + ".json") for name in SUITES[args.suite]}
    if services and args.makotoc:
        service_sources(work / "services")
    for name, path in paths.items():
        path.write_bytes(core(name, args))
    if args.libraries:
        require(library_pins(args.libraries.resolve()) == pins, "library sources changed during emission")
    rust_sources = rust(work, list(paths.values()), args.jobs, args.declarations)
    changed = print_controls(work, paths["transfer"]) if args.print_controls else []
    sources = lean(work, [*paths.values(), *changed], args.jobs, [p.resolve() for p in args.lean_cache],
                   args.declarations, host_questions=args.host_questions)
    packages, producer = {}, None
    for name, path in paths.items():
        expected = read(path.with_suffix(".ukehi"))
        actual = read(Path(str(path) + ".lean-observation"))
        row = packages[name] = compare(name, path.read_bytes(), expected, actual, args.declarations)
        if args.windows_inputs or args.reviewed:
            ofuda = released_bytes(name, args)
            doc = json.loads(ofuda, object_pairs_hook=unique)
            release(name, expected, doc)
            identity = {"target": doc["codegen"]["target"], "build": doc["toolchain"]["build"]}
            require(producer is None or producer == identity, "mixed Windows targets or compiler builds")
            producer = identity
            row["ofuda_sha256"] = sha(ofuda)
        print(f"{name}: {row['equal']}/{row['bodies']} equal, {row['compared']}/{row['total']} goals, "
              f"{row['recognized']}/{row['additional']} lemma laws recognized, "
              f"static {row['accepted']}, layered {row['layered']}, spec model {row['modeled']}, "
              f"entry {row['entry_run']}, refused {row['refused']}")
    controls = check_controls(changed, packages)
    totals = {key: sum(row[key] for row in packages.values())
              for key in ("bodies", "equal", "matched", "compared", "total", "additional", "recognized")}
    report = {
        "suite": args.suite,
        "declarations": args.declarations,
        "host_questions": args.host_questions,
        "packages": packages,
        "reused_oleans": bool(args.lean_cache),
        "lean": sources,
        "rust": rust_sources,
        "libraries": pins,
        "producer": producer,
        "totals": totals,
        "controls": controls,
    }
    (work / "report.json").write_text(
        json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )
    print(f"Compared {totals['equal']}/{totals['bodies']} bodies, {totals['compared']}/{totals['total']} goals. "
          f"{totals['recognized']}/{totals['additional']} additional lemma laws recognized. "
          f"{len(controls)} print mutations rejected. "
          "Goal validity is not checked by this comparison.")
    if args.require_all and any(row["refused"] for row in packages.values()):
        parser.error("at least one function was refused")


if __name__ == "__main__":
    main()
