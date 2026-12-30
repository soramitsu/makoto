"""Check ghost blocks, execution erasure and ordered Ukehi rows on compiled Core.

Use the pinned Lean and an offline Cargo cache. Set KAMOTSU to the matching
compiler driver, or supply prebuilt S1_PACKAGE and S1_CALLS. Without --proof,
the audit replays all byte, call and obligation dependencies from source.
"""

import argparse
import copy
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOFS = (
    "DataErasedVarintPublicRoundtrip",
    "DataErasedDemand",
    "DataErasedTransfer",
    "DataErasedDivide",
    "DataErasedCurrencyLimits",
    "DataErasedVarintLimits",
)
PARENTS = ("DataBytes", "DataGoalReturn", "DataCallPlaces", "DataGoalMeaning")
TARGETS = (
    "joined",
    "Choice.guarded",
    "Choice.exhaustive",
    "Choice.tagHit",
    "Choice.selected",
    "Choice.coveredSlot",
    "Choice.finished",
    "Choice.covered",
    "Scoped.finalized",
    "Scoped.proved",
    "Named.guarded",
    "Named.emitted",
    "Named.checked",
    "checked",
    "valid",
    "erased",
    "staticStep",
    "erasedStep",
    "fork",
    "fromTests",
    "atArm",
    "switchArms",
    "loopsBy",
    "loopStep",
    "allArms",
    "stepAt",
    "every",
    "runs",
    "wireEq",
    "exactRead",
    "fromBytes",
    "proved",
    "discharged",
    "skip",
    "histories",
    "refusal",
    "learn",
    "reduced",
    "startReady",
    "suffix",
    "charge",
    "safePrefix",
    "haltsPrefix",
    "prepared",
    "safeEntry",
    "totalEntry",
    "inputOK",
    "returnsTrue",
    "verified",
    "Interleaved.slotsOf_eq",
    "Interleaved.patterns",
    "Interleaved.armAt",
    "Interleaved.selected",
    "Interleaved.touchedArms",
    "Interleaved.projectedPhases",
    "Interleaved.allArms",
    "Interleaved.stable",
    "Interleaved.play",
    "Interleaved.planned",
    "Interleaved.stepAt",
    "Interleaved.mapped",
    "Interleaved.jump",
    "Interleaved.ranked",
    "Interleaved.actions",
    "Interleaved.phases",
    "Interleaved.present",
    "Interleaved.next",
    "Interleaved.full",
    "Interleaved.calls",
    "Interleaved.reply",
    "Interleaved.timing",
    "Interleaved.paired",
    "Interleaved.token",
    "Interleaved.every",
    "Interleaved.runs",
    "Interleaved.prepared",
    "Interleaved.safeEntry",
    "Interleaved.totalEntry",
    "Interleaved.verified",
    "Interleaved.entry",
    "Interleaved.fromBytes",
    "Interleaved.Table.retained",
    "Interleaved.Table.restored",
    "Interleaved.Table.fitsEq",
    "Interleaved.Table.lendEq",
    "Interleaved.Table.prepareEq",
    "Interleaved.Table.shapeEq",
    "Interleaved.Table.finishEq",
    "Interleaved.Table.answerEq",
    "Interleaved.Table.invokeEq",
    "Interleaved.Table.reaches",
    "Interleaved.Table.performed",
    "Interleaved.Table.planEq",
    "Interleaved.Table.playTable",
    "Interleaved.Table.calleeSlot",
    "Interleaved.Table.calleeArms",
    "Interleaved.Table.both",
    "Interleaved.Table.nextTable",
    "Interleaved.Table.effectEq",
    "Interleaved.Table.pairedTable",
    "Interleaved.Table.entry",
    "Interleaved.Table.Compatible.carry",
    "Interleaved.Table.Compatible.field",
    "Interleaved.Table.Compatible.names",
    "Interleaved.Table.Compatible.mean",
    "Interleaved.Table.Compatible.pre",
    "Interleaved.Table.Compatible.post",
    "Interleaved.Table.Compatible.sem",
    "Interleaved.Table.Compatible.valid",
    "Interleaved.Table.Compatible.all",
    "Interleaved.Table.entries",
    "Interleaved.Table.originalVerified",
    "Interleaved.Table.allVerified",
    "Interleaved.Table.originalSafe",
    "Interleaved.Table.safeVerified",
    "Interleaved.Table.packageCorrect",
    "Interleaved.Table.correctBytes",
    "Interleaved.Table.packageVerified",
    "Interleaved.Table.Evidence.valid",
    "Interleaved.Table.Evidence.verified",
    "Interleaved.Table.Evidence.direct",
    "Interleaved.Table.projectionCorrect",
    "Interleaved.Table.alternative",
    "Interleaved.Table.Demand.slot",
    "Interleaved.Table.Demand.allSlots",
    "Interleaved.Table.Demand.allCases",
    "Interleaved.Table.Demand.project",
    "Interleaved.Table.Demand.checked",
    "Interleaved.Table.Demand.verified",
    "Interleaved.Table.Receipts.paired",
    "Interleaved.Table.Receipts.addressed",
    "Interleaved.Table.Receipts.bound",
    "Interleaved.Table.Receipts.replayed",
    "Interleaved.Table.Receipts.covered",
    "Interleaved.Table.Receipts.verified",
    "Interleaved.Table.SourceProof.declared",
    "Interleaved.Table.SourceProof.endProved",
    "Interleaved.Table.SourceProof.registered",
    "Interleaved.Table.SourceProof.instantiated",
    "Interleaved.Table.SourceProof.verified",
    "Interleaved.Table.Transfer.integer",
    "Interleaved.Table.Transfer.supplied",
    "Interleaved.Table.Transfer.independent",
    "Interleaved.Table.Transfer.bound",
    "Interleaved.Table.Transfer.opened",
    "Interleaved.Table.Transfer.meaning",
    "Interleaved.Table.Transfer.carrier",
    "Interleaved.Table.Transfer.renamed",
    "Interleaved.Table.Transfer.useRow",
    "Interleaved.Table.Transfer.forward",
    "Interleaved.Table.Transfer.enabled",
    "Interleaved.Table.Transfer.transferred",
    "Interleaved.Table.Transfer.discharge",
    "Interleaved.Table.Transfer.verified",
    "Interleaved.Table.followsCode",
    "Interleaved.Table.calleeSlots",
    "Interleaved.Table.correct",
    "Interleaved.Table.safeCalls",
    "Interleaved.Table.terminates",
    "Interleaved.Table.totalStack",
    "Interleaved.Table.atMember",
    "Interleaved.Table.accepted",
    "Interleaved.Table.bodyRow",
    "Interleaved.Table.layers",
    "Interleaved.Table.coverage",
    "Interleaved.Table.generated",
    "Interleaved.Table.safeTable",
    "Interleaved.Table.totalTable",
    "Interleaved.Table.fromBytes",
    "Interleaved.Table.connected",
    "Interleaved.Table.decided",
    "Interleaved.Table.checkedRows",
    "Interleaved.Table.transfer",
    "Interleaved.Table.returnsTrue",
    "Interleaved.Table.verified",
    "Interleaved.Table.unsigned",
    "Interleaved.Table.Shapes.Pattern.sound",
    "Interleaved.Table.Shapes.checked",
    "Interleaved.Table.Shapes.bounded",
    "Interleaved.Table.Shapes.zzValue",
    "Interleaved.Table.Shapes.unzzValue",
    "Interleaved.Table.Shapes.judgedCases",
    "Interleaved.Table.Shapes.intEq",
    "Interleaved.Table.Shapes.rendered",
    "Interleaved.Table.Shapes.equations",
    "Interleaved.Table.Shapes.sound",
    "Interleaved.Table.Shapes.allRows",
    "Interleaved.Table.Shapes.independent",
    "Interleaved.Table.Shapes.verified",
    "Decimal.positive",
    "Decimal.exactBound",
    "Decimal.boundedWidth",
    "Decimal.equation",
    "Decimal.valid",
    "Decimal.pre",
    "Decimal.result",
    "Decimal.verified",
    "Universal.Ready.extend",
    "Universal.Ready.join",
    "Universal.gathered",
    "Universal.universal",
    "Universal.justified",
    "Universal.guardedConclusion",
    "Universal.exported",
    "Universal.representative",
    "Universal.layerSound",
    "Universal.nested",
    "Universal.generated",
    "Universal.excluded",
    "Universal.components",
    "Universal.valid",
    "Universal.allRows",
    "Universal.verified",
    "Binding.roundtrip",
    "Binding.mathFit",
    "Binding.boolFit",
    "Binding.fits",
    "Binding.learned",
    "Interleaved.Table.Reserved.original",
    "Interleaved.Table.Reserved.prepared",
    "Interleaved.Table.Reserved.declared",
    "Interleaved.Table.Reserved.param",
    "Interleaved.Table.Reserved.fitsAt",
    "Interleaved.Table.Reserved.admissible",
    "Interleaved.Table.Reserved.precondition",
    "Interleaved.Table.Reserved.verified",
    "Interleaved.Table.Reserved.transfer",
    "Interleaved.Table.Reserved.executes",
    "Divisor.emitted",
    "Divisor.above",
    "Divisor.proved",
    "Divisor.verified",
    "Divisor.executes",
    "Subrange.fits",
    "Subrange.learned",
    "Subrange.unchanged",
    "Subrange.fitsAfterWrite",
    "Subrange.valid",
    "Subrange.complete",
    "sameTerm",
    "transport",
    "Currency.countInt",
    "Currency.widthOnly",
    "Currency.digitCount",
    "Currency.Written.digit",
    "Currency.Written.append",
    "Currency.Written.step",
    "Currency.Written.value",
    "Currency.checked",
    "Currency.intact",
    "Currency.unchanged",
    "Currency.returned",
    "Currency.fromBytes",
    "Currency.capacityExact",
    "Currency.anyBudget",
    "Currency.total",
    "Interleaved.Table.sameOutcome",
    "Interleaved.Table.everyBudget",
    "Interleaved.Table.fromBytesAt",
    "Varint.Public.anyBudget",
    "Varint.Public.anyPut",
    "Varint.Public.anyRead",
    "Currency.numeral",
    "Currency.ready",
    "Currency.emitted",
    "Currency.isDigit",
    "Currency.areDigits",
    "Currency.decimal",
    "Currency.runAt",
    "Currency.length",
    "Currency.wellFormed",
    "Currency.accepts",
    "Currency.result",
    "Currency.amountOf",
    "Currency.width",
    "Currency.digitsEq",
    "Currency.decEq",
    "Currency.guardEq",
    "Currency.runEq",
    "Currency.formedEq",
    "Currency.amountEq",
    "Currency.acceptedEq",
    "Currency.canonicalEq",
    "Currency.widthEq",
    "Currency.equations",
    "Currency.fraction",
    "Currency.finish",
    "Currency.formatted",
    "Currency.finalLaw",
    "Currency.sound",
    "Currency.shown",
    "Currency.equation",
    "Currency.parameters",
    "Currency.matched",
    "Currency.suffix",
    "Currency.decodeAgrees",
    "Currency.digitsAgree",
    "Currency.verified",
    "Currency.projected",
    "Currency.restores",
    "Currency.member",
    "Currency.prefixCount",
    "Currency.followed",
    "Currency.Whole.run",
    "Currency.retained",
    "Currency.hasDigits",
    "Currency.valueOf",
    "Currency.produced",
    "Formatter.valid",
    "Formatter.fixedSlot",
    "Formatter.Fixed.length",
    "Formatter.Fixed.add",
    "Formatter.agreements",
    "Formatter.preservation",
    "Formatter.lengthPrefix",
    "Formatter.bounded",
    "Formatter.leadingByte",
    "Formatter.sound",
    "Formatter.complete",
    "Formatter.result",
    "Formatter.sized",
    "Formatter.keeps",
    "Formatter.beforeEnd",
    "Formatter.cells",
    "Formatter.updated",
    "Formatter.actual",
    "Formatter.pointer",
    "Formatter.verified",
    "Snapshot.asSlice",
    "Snapshot.copied",
    "Snapshot.learn",
    "Snapshot.step",
    "Snapshot.repeated",
    "Snapshot.readValid",
    "Little.frame",
    "Little.together",
    "Little.four",
    "Little.eight",
    "Little.adjacent",
    "Little.equationVal",
    "Little.writesHolds",
    "Little.equations",
    "Little.selected",
    "Little.covers",
    "Little.replacedSize",
    "Little.unchanged",
    "Little.contents",
    "Little.updated",
    "Little.fourValue",
    "Little.valid",
    "Little.allRows",
    "Little.recognized",
    "Little.requires",
    "Little.written",
    "Little.promised",
    "Little.prepared",
    "Little.actualResult",
    "Little.verified",
    "Little.contentsOf",
    "Varint.frame",
    "Varint.stopAt",
    "Varint.accepts",
    "Varint.keyBound",
    "Varint.hornerInt",
    "Varint.preserve",
    "Varint.Parts.frame",
    "Varint.Parts.shortest",
    "Varint.contextParts",
    "Varint.field",
    "Varint.accepted",
    "Varint.read",
    "Varint.keyRead",
    "Varint.valReadBack",
    "Varint.valid",
    "Varint.shown",
    "Varint.fourInputs",
    "Varint.equation",
    "Varint.valueEquations",
    "Varint.equations",
    "Varint.prepared",
    "Varint.callerChecked",
    "Varint.allRows",
    "Varint.fromBytes",
    "Varint.Encode.lowBits",
    "Varint.Scan.initial",
    "Varint.Scan.tested",
    "Varint.Scan.taking",
    "Varint.Scan.exiting",
    "Varint.Fold.positive",
    "Varint.Fold.nonnegative",
    "Varint.Fold.mono",
    "Varint.Fold.decrease",
    "Varint.Fold.mod128",
    "Varint.Fold.decoded",
    "Varint.Fold.safe",
    "Varint.Fold.exactValue",
    "Varint.Decode.locate",
    "Varint.Decode.rejected",
    "Varint.Decode.equivalent",
    "Varint.Put.width_step",
    "Varint.Put.snoc",
    "Varint.Put.enough",
    "Varint.Put.increment",
    "Varint.Put.write",
    "Varint.Put.firstDigit",
    "Varint.Put.lastDigit",
    "Varint.Put.extend",
    "Varint.Put.continuationIff",
    "Varint.Put.outsideIff",
    "Varint.Put.Write.continues",
    "Varint.Put.Write.outside",
    "Varint.proved",
    "Varint.callees",
    "Varint.verified",
    "Varint.closure",
    "Varint.member",
    "Varint.Public.matched",
    "Varint.Public.paramsOf",
    "Varint.Public.written",
    "Varint.Public.readBack",
    "Varint.Public.bufferFits",
    "Varint.Public.bufferCleared",
    "Varint.Public.offset",
    "Varint.Public.putReady",
    "Varint.Public.readReady",
    "Varint.Public.survives",
    "Varint.Public.valueType",
    "Varint.Public.restored",
    "Varint.Public.byteList",
    "Varint.Public.bytesOf",
    "Varint.Public.result",
    "Varint.Public.imageBuffer",
    "Varint.Public.bytesWritten",
    "Varint.Public.bytesRead",
    "Varint.Public.checked",
    "Varint.Public.putVarint",
    "Varint.Public.readVarint",
    "Varint.Public.readsWritten",
    "Varint.Public.roundtrip",
)

MANIFEST = """[package]
name = "{name}"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
alloc = true
time = true
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fragment(file, start, stop):
    text = (HERE / file).read_text(encoding="utf-8")
    require(
        text.count(start) == text.count(stop) == 1,
        f"changed printer boundaries in {file}",
    )
    return text[text.index(start) : text.index(stop, text.index(start))]


def prepare_core_stack():
    """Give Lean's main thread room for Raw.little to recurse over the Core bytes."""
    try:
        import resource
    except ImportError:
        return
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    wanted = 128 * 1024 * 1024
    limit = wanted if hard == resource.RLIM_INFINITY else min(wanted, hard)
    if soft != resource.RLIM_INFINITY and soft < limit:
        resource.setrlimit(resource.RLIMIT_STACK, (limit, hard))


def driver(name, tree):
    return (
        os.environ.get(name.upper())
        or subprocess.check_output(
            ["sh", HERE / "service_build.sh", name, tree], encoding="utf-8"
        ).strip()
    )


def write_names(path, items):
    path.write_text("".join(item + "\n" for item in items), encoding="utf-8")
    return path


def replay(tree, proof, jobs):
    package = driver("s1_package", tree)
    calls = driver("s1_calls", tree)
    logs = tree / "logs"
    logs.mkdir()

    def imports(label, names):
        roots = write_names(logs / label, names)
        listing = subprocess.check_output(
            [package, "collect", roots, HERE, tree], encoding="utf-8"
        )
        return dict(line.split() for line in listing.splitlines())

    files = (*PARENTS, "DataPackageFiles")
    parents = imports("parents", (*files, "DataPackageLaws", "DataLemmaQuestions"))
    reused = {}
    if proof is not None:
        # Older caches can stop at the byte and call layers, or the
        # package checker without file replay. Check the entire closure
        # of the objects we reuse and rebuild every later layer.
        if all(
            (proof / (module + ".olean")).is_file()
            for module in ("DataPackageFiles", "DataPackageLaws", "DataLemmaQuestions")
        ):
            reused = parents
        elif (proof / "DataPackageFiles.olean").is_file():
            reused = imports("base", files)
        elif (proof / "DataPackage.olean").is_file():
            reused = imports("base", (*PARENTS, "DataPackage"))
        else:
            reused = imports("base", PARENTS)
        for rel in reused.values():
            path = proof / rel
            require(
                path.read_bytes() == (tree / rel).read_bytes(), "changed parent " + rel
            )
            obj = path.with_suffix(".olean").resolve(strict=True)
            (tree / rel).with_suffix(".olean").symlink_to(obj)

    printer = (
        "import DataGoalGen\n"
        + "open Makoto.S1.Schema Makoto.S1.Raw Makoto.S1.Raw.Full Makoto.S1.Raw.Full.Goal\n"
        + fragment("DataGoalVM.lean", "private def spelled ", "private def functions ")
        + "def erasedRows := shown\n"
    )
    (tree / "ErasedPrinter.lean").write_text(printer, encoding="utf-8")
    schedule = write_names(logs / "schedule", [*PROOFS, "ErasedPrinter"])
    layers = subprocess.check_output(
        [package, "layers", schedule, HERE, tree], encoding="utf-8"
    ).splitlines()
    fresh = []
    modules = []
    for layer in layers:
        batch = []
        for name in layer.split():
            if name not in reused:
                batch.append(name)
            if name not in parents and name != "ErasedPrinter":
                modules.append(name)
        if batch:
            fresh.append(" ".join(batch))
    write_names(logs / "layers", fresh)
    roots = write_names(logs / "roots", PROOFS)
    selected = write_names(logs / "modules", modules)
    targets = write_names(
        logs / "targets",
        [
            *("Makoto.S1.Raw.Full.Goal.Erased." + name for name in TARGETS),
            "Makoto.S1.Raw.Full.Calls.Extend.rejectedCall",
            "Makoto.S1.Raw.Full.Calls.Extend.rejectedStatement",
            "Makoto.S1.Raw.Full.Calls.Extend.rejectedEffect",
            "Makoto.S1.Raw.Full.Calls.Extend.rejectedRun",
            "Makoto.S1.Raw.Full.Calls.Extend.rejectedEntry",
            "Makoto.S1.Raw.Full.Calls.Extend.Erased.reachLimit",
            "Makoto.S1.Raw.Full.Calls.Extend.Erased.performLimit",
            "Makoto.S1.Raw.Full.Calls.Extend.Erased.executeLimit",
            "Makoto.S1.Raw.Full.Calls.Extend.Erased.enterLimit",
        ],
    )
    audit = subprocess.check_output([calls, "theorems", roots, selected, targets])
    (logs / "check.lean").write_bytes(audit)
    sources = {p: p.read_bytes() for p in tree.rglob("*.lean")}
    subprocess.run(
        ["sh", ROOT / "formal/native/s1_package/replay.sh", tree, logs, str(jobs)],
        check=True,
    )
    for path, data in sources.items():
        require(path.read_bytes() == data, f"changed Lean input {path}")
    print((logs / "audit").read_text(encoding="utf-8"), end="", flush=True)


def execute(tree, probe, *inputs):
    args = ["--run", HERE / probe, *inputs]
    result = subprocess.run(
        ["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", *args],
        cwd=tree,
        env=dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1"),
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(result.returncode == 0, f"failed {args}\n{result.stdout[-3500:]}")
    return result.stdout.splitlines()


def compile_package(tree, compiler, folder, module=None):
    package = tree / Path(folder).name
    if module is None:
        root = ROOT / folder
        files = {
            package / p.relative_to(root): p.read_text(encoding="utf-8").encode("utf-8")
            for p in [root / "Kamotsu.toml", *(root / "src").rglob("*.mkt")]
        }
    else:
        files = {
            package / "Kamotsu.toml": MANIFEST.format(name=folder).encode("utf-8"),
            package / "src/main.mkt": (HERE / (module + ".mkt")).read_bytes(),
        }
    for path, data in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    raw = subprocess.check_output([compiler, "emit-core", package], cwd=tree)
    require(
        all(path.read_bytes() == data for path, data in files.items()),
        f"source changed during compilation of {folder}",
    )
    core = tree / (package.name + ".json")
    core.write_bytes(raw.removesuffix(b"\r\n").removesuffix(b"\n"))
    return core


def digest(kind, data):
    prefix = f"makoto.{kind}.v1\0".encode("ascii")
    return "sha256:" + hashlib.sha256(prefix + data).hexdigest()


def receipt_table(tree, core, tool, env):
    name = core.stem
    package = tree / ("release-" + name)
    src = package / "src/main.mkt"
    src.parent.mkdir(parents=True)
    manifest = package / "Kamotsu.toml"
    # The release fixtures use neither grant from the common test manifest.
    sources = {
        src: (tree / name / "src/main.mkt").read_bytes(),
        manifest: MANIFEST.split("[capabilities]")[0].format(name=name).encode(),
    }
    for path, data in sources.items():
        path.write_bytes(data)

    def run(*args):
        subprocess.run(
            [tool, "--package", package, *args], cwd=tree, env=env, check=True
        )
        require(
            all(p.read_bytes() == data for p, data in sources.items()),
            "release source changed",
        )

    run("prove", "--native-proofs")
    build = ("build", "--release", "--native-proofs", "--locked", "--unreviewed")
    run(*build)
    target = package / "target/release"
    artifact = target / (name + ".exe" if os.name == "nt" else name)
    ofuda = target / (name + ".ofuda")
    run("verify", ofuda, artifact, "--unreviewed")
    record = json.loads(ofuda.read_bytes())
    raw = core.read_bytes()
    require(record["core"] == digest("core", raw), "release Core differs")
    require(not record["assumptions"], "unexpected assumptions")
    program = json.loads(raw)
    fns = program["fns"] + program["lemmas"]
    indices = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(fns)}
    require(len(indices) == len(fns), "ambiguous function name")
    counts = [0] * len(fns)
    output = tree / (name + "-receipts")
    output.mkdir()
    (output / "core.json").write_bytes(raw)
    (output / "base").write_bytes(bytes.fromhex(record["base"].removeprefix("sha256:")))
    files = [ofuda, artifact, package / "Kamotsu.lock"]
    for g in record["obligations"]:
        require(g["status"] == "proved" and not g["axioms"], "unexpected proof status")
        item = g["id"].split("#", 1)[0]
        i = indices[tuple(item.rsplit("::", 1))]
        key = g["evidence"].removeprefix("sha256:")
        require(
            len(key) == 64 and all(c in "0123456789abcdef" for c in key),
            "invalid receipt name",
        )
        path = target / (name + ".evidence") / key
        cert = path.read_bytes()
        require(g["evidence"] == digest("evidence", cert), "receipt digest mismatch")
        files.append(path)
        (output / f"{i}.{counts[i]}.cert").write_bytes(cert)
        goal = bytes.fromhex(g["goal"].removeprefix("sha256:"))
        (output / f"{i}.{counts[i]}.goal").write_bytes(goal)
        counts[i] += 1
    write_names(output / "counts", map(str, counts))
    first = {p: p.read_bytes() for p in files}
    run(*build)
    require(
        all(p.read_bytes() == b for p, b in first.items()), "locked release changed"
    )
    return output


def release_proofs(
    tree,
    compiler,
    contracts,
    limited,
    internal,
    switched,
    repeated,
    bindings,
    divisor,
    fixture,
    nested,
    applied,
    expression,
):
    tool = Path(os.environ["KAMOTSU"]).resolve(strict=True)
    tools = {p: hashlib.sha256(p.read_bytes()).digest() for p in [tool, compiler]}
    path = os.pathsep.join(
        item
        for item in os.get_exec_path()
        if item and not any(shutil.which(name, path=item) for name in ["lean", "elan"])
    )
    env = dict(os.environ, PATH=path, KAMOTSU=str(tool))
    inputs = [
        receipt_table(tree, core, tool, env)
        for core in [
            contracts,
            limited,
            internal,
            switched,
            repeated,
            bindings,
            divisor,
            fixture,
            nested,
            applied,
            expression,
        ]
    ]
    require(
        all(hashlib.sha256(p.read_bytes()).digest() == d for p, d in tools.items()),
        "changed tools",
    )
    expected = (
        "54 native receipts verified in seven programs, "
        "84 table edits, 14 input edits, 7 loop edits, 6 binding edits and 5 divisor edits rejected"
    )
    require(
        execute(tree, "DataErasedReceiptsProbe.lean", *inputs[:7]) == [expected],
        "receipt replay changed",
    )
    print(expected)
    proven = (
        "35 native receipts and 7 instantiated laws checked, "
        "28 invalid derivations, 4 wrong maps and 32 incomplete or changed tables rejected"
    )
    require(
        execute(tree, "DataErasedSourceProofProbe.lean", *inputs[7:]) == [proven],
        "lemma release replay changed",
    )
    print(proven)


def reject_assumption(tree, compiler):
    folder = tree / "ghostrefusal"
    (folder / "src").mkdir(parents=True)
    (folder / "Kamotsu.toml").write_text(
        MANIFEST.format(name=folder.name), encoding="utf-8"
    )
    text = (HERE / "DataErasedStrengthen.mkt").read_text(encoding="utf-8")
    changed = text.replace("assert x == y;", "assume x == y;", 1)
    require(text != changed, "missing assertion")
    (folder / "src/main.mkt").write_text(changed, encoding="utf-8")
    result = subprocess.run(
        [compiler, "emit-core", folder], cwd=tree, capture_output=True
    )
    require(
        result.returncode != 0
        and b"K0203" in result.stderr
        and b"K0208" in result.stderr,
        "compiler accepted an assumption or gave an unexpected diagnostic",
    )


def edits(tree, arms):
    original = json.loads(arms.read_bytes())
    for i in range(14):
        program = copy.deepcopy(original)
        f = program["fns"][5]
        head, proof, last = f["body"]
        sides = head["kind"]["Ghost"]["If"]
        by = proof["kind"]["Ghost"]["AssertBy"]
        if i == 0:
            last["kind"]["Return"]["value"]["Const"]["Bool"] = False
        elif i == 1:
            f["ensures"] = []
        elif i == 2:
            f["requires"] = [dict(f["ensures"][0], prop=sides["cond"])]
        elif i == 3:
            f["params"][0]["mode"] = "Ref"
        elif i == 4:
            f["locals"][0]["ghost"] = True
        elif i == 5:
            f["ret"] = {"Int": "U32"}
        elif i == 6:
            f["body"].pop()
        elif i == 7:
            f["body"] = [head, last, proof]
        elif i == 8:
            sides["cond"]["kind"]["Binary"][0] = "Lt"
        elif i == 9:
            by["prop"]["kind"]["Binary"][0] = "And"
        elif i == 10:
            core = program["lemmas"][0]["requires"][0]["prop"]
            core["kind"]["Binary"][2]["kind"]["Int"] = "2"
        elif i == 11:
            program["lemmas"][0]["ensures"][0]["prop"]["kind"]["Binary"][0] = "Lt"
        elif i == 12:
            sides["then_steps"][0]["kind"]["LemmaCall"]["lemma"] = 1
        else:
            by["steps"][0]["kind"]["If"]["else_steps"] = [sides["else_steps"][0]]
        path = tree / f"invalid_{i}.json"
        path.write_bytes(
            json.dumps(program, separators=(",", ":"), sort_keys=True).encode()
        )
        yield path


def interleaved_edits(tree, compiled):
    original = json.loads(compiled.read_bytes())
    for i in range(8):
        program = copy.deepcopy(original)
        body = program["fns"][5]["body"]
        sides = body[1]["kind"]["Ghost"]["If"]
        by = body[3]["kind"]["Ghost"]["AssertBy"]
        if i == 0:
            sides["cond"]["kind"]["Binary"][0] = "Lt"
        elif i == 1:
            sides["then_steps"][0]["kind"]["LemmaCall"]["lemma"] = 9
        elif i == 2:
            by["prop"]["kind"]["Binary"][0] = "And"
        elif i == 3:
            body[2]["kind"]["If"]["then_block"][0]["kind"]["Ghost"]["Assert"]["prop"][
                "kind"
            ] = {"Bool": False}
        elif i == 4:
            program["lemmas"][0]["ensures"][0]["prop"]["kind"]["Binary"][0] = "Lt"
        elif i == 5:
            program["fns"][5]["ensures"] = []
        elif i == 6:
            body[6]["kind"]["Return"]["value"]["Const"]["Bool"] = False
        else:
            body[5]["kind"]["If"]["then_block"][0]["kind"]["Return"]["value"]["Const"][
                "Bool"
            ] = False
        path = tree / f"changed_{i}.json"
        path.write_bytes(
            json.dumps(program, separators=(",", ":"), sort_keys=True).encode()
        )
        yield path


def production(
    tree,
    jobs,
    prost,
    echo,
    fixture,
    branch,
    amount,
    mixed,
    nested,
    universal,
    branched,
    patterns,
    scoped,
    deep,
    finite,
    named,
    ordered,
    contracts,
    limited,
    demanded,
    internal,
    switched,
    repeated,
    bindings,
    applied,
    expression,
    division,
    divisor,
):
    source = tree / "source"
    source.mkdir()
    for rel in (
        "Cargo.toml",
        "Cargo.lock",
        "formal/lean/Makoto/Prelude.lean",
        "formal/lean/Makoto/V2.lean",
    ):
        (source / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, source / rel)
    for rel in ("crates", "std"):
        shutil.copytree(
            ROOT / rel, source / rel, ignore=shutil.ignore_patterns(".git", "target")
        )
    examples = source / "crates/ukehi/examples"
    examples.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "data_erased.rs", examples / "data_erased.rs")
    (examples / "erased_printer.inc").write_text(
        fragment("data_goal.rs", "fn carrier(", "fn check("), encoding="utf-8"
    )
    env = dict(os.environ, CARGO_TARGET_DIR=str(source / "target"))
    cmd = [
        "cargo",
        "run",
        "-q",
        "--locked",
        "--offline",
        "-j",
        str(jobs),
        "-p",
        "ukehi",
        "--example",
        "data_erased",
        "--",
    ]
    rows = []
    for path, slots in [
        (prost, ["41", "42", "44"]),
        (echo, ["17"]),
        (fixture, ["5"]),
        (branch, ["5"]),
        (amount, ["15"]),
        (mixed, ["5"]),
        (nested, ["5", "6", "7"]),
        (prost, ["9", "10", "11", "12", "15", "17"]),
        (universal, ["5", "6"]),
        (prost, ["21", "47"]),
        (branched, ["5"]),
        (patterns, ["5"]),
        (scoped, ["5"]),
        (deep, ["5"]),
        (finite, ["5"]),
        (named, ["5"]),
        (ordered, ["5"]),
        (contracts, ["5", "6", "7"]),
        (limited, ["5"]),
        (demanded, ["5", "6"]),
        (internal, ["5", "6"]),
        (switched, ["5", "6"]),
        (repeated, ["5", "6"]),
        (bindings, ["5"]),
        (applied, ["5", "6"]),
        (expression, ["5", "6"]),
        (prost, ["20"]),
        (prost, ["7", "8", "23", "30", "31"]),
        (amount, ["10", "16"]),
        (division, ["5", "6"]),
        (divisor, ["5", "6"]),
    ]:
        rows.extend(
            subprocess.check_output(
                [*cmd, path, *slots], cwd=source, env=env, text=True
            ).splitlines()
        )
    return rows


def check(args):
    require(args.jobs > 0, "expected a positive worker count")
    tree = args.work.resolve()
    for rel in ("crates", "std"):
        require(not tree.is_relative_to(ROOT / rel), f"work inside {rel}")
    tree.mkdir()
    proof = args.proof.resolve(strict=True) if args.proof else None
    replay(tree, proof, args.jobs)
    prepare_core_stack()
    compiler = args.compiler.resolve(strict=True)
    prost = compile_package(tree, compiler, "libraries/prost")
    amount = compile_package(tree, compiler, "examples/0.2/amount")
    echo = args.echo.resolve(strict=True)
    fixture = compile_package(tree, compiler, "ghostarms", "DataErased")
    branch = compile_package(tree, compiler, "ghostruntime", "DataErasedRuntime")
    mixed = compile_package(tree, compiler, "ghostmatch", "DataErasedMatch")
    nested = compile_package(tree, compiler, "ghosttable", "DataErasedTable")
    universal = compile_package(tree, compiler, "ghostforall", "DataErasedForall")
    branched = compile_package(tree, compiler, "ghosttree", "DataErasedTree")
    patterns = compile_package(tree, compiler, "ghostchoice", "DataErasedChoice")
    scoped = compile_package(tree, compiler, "ghostlocals", "DataErasedLocals")
    deep = compile_package(tree, compiler, "ghostdeep", "DataErasedDeep")
    finite = compile_package(tree, compiler, "ghostfinite", "DataErasedFinite")
    named = compile_package(tree, compiler, "ghostnamed", "DataErasedNamed")
    ordered = compile_package(tree, compiler, "ghostorder", "DataErasedOrder")
    contracts = compile_package(tree, compiler, "ghostorig", "DataErasedOriginal")
    limited = compile_package(tree, compiler, "ghostsafe", "DataErasedSafety")
    demanded = compile_package(tree, compiler, "ghostdemand", "DataErasedStrengthen")
    internal = compile_package(tree, compiler, "ghostbranch", "DataErasedBranch")
    switched = compile_package(tree, compiler, "ghostswitch", "DataErasedSwitch")
    repeated = compile_package(tree, compiler, "ghostloop", "DataErasedLoop")
    bindings = compile_package(tree, compiler, "ghostnumber", "DataErasedNumber")
    applied = compile_package(tree, compiler, "ghostapply", "DataErasedTransfer")
    expression = compile_package(tree, compiler, "ghostexpr", "DataErasedExpression")
    division = compile_package(tree, compiler, "ghostdivide", "DataErasedDivide")
    divisor = compile_package(tree, compiler, "ghostdivisor", "DataErasedGuardedDivide")
    reject_assumption(tree, compiler)
    original = (prost, amount, echo, fixture)
    changes = list(edits(tree, fixture))
    mixed_changes = list(interleaved_edits(tree, mixed))
    files = {
        p: p.read_bytes()
        for p in (
            *original,
            branch,
            mixed,
            nested,
            universal,
            branched,
            patterns,
            scoped,
            deep,
            finite,
            named,
            ordered,
            contracts,
            limited,
            demanded,
            internal,
            switched,
            repeated,
            bindings,
            applied,
            expression,
            division,
            divisor,
            *changes,
            *mixed_changes,
        )
    }
    expected = production(
        tree,
        args.jobs,
        prost,
        echo,
        fixture,
        branch,
        amount,
        mixed,
        nested,
        universal,
        branched,
        patterns,
        scoped,
        deep,
        finite,
        named,
        ordered,
        contracts,
        limited,
        demanded,
        internal,
        switched,
        repeated,
        bindings,
        applied,
        expression,
        division,
        divisor,
    )
    rows = execute(tree, "DataErasedProbe.lean", *original)
    runtime = execute(
        tree, "DataErasedRuntimeProbe.lean", fixture, branch, amount, *changes
    )
    summary = (
        "196 returns, 1316 budget limits, 75 digit counts and 14 decoded edits rejected"
    )
    require(runtime and runtime[-1] == summary, "runtime results changed")
    interleaved = execute(
        tree, "DataErasedMatchProbe.lean", mixed, prost, *mixed_changes
    )
    paired = (
        "27 matched returns, 81 matched limits, 8 rejected edits and 16 edited runs"
    )
    require(interleaved and interleaved[-1] == paired, "projected execution changed")
    table = execute(tree, "DataErasedTableProbe.lean", nested, prost)
    signed = (
        "93 proved, 6 verified entries, 39 matched returns, 117 matched limits, "
        "12 fixture controls, 78 false claims, 59 missing hypotheses, 2 exchanged bodies "
        "and 3 changed returns rejected"
    )
    require(table and table[-1] == signed, "call closure results changed")
    digits = (
        "17 digit goals proved, 5 returns, 15 limits, 17 false goals "
        "and 8 changed inputs rejected"
    )
    require(
        execute(tree, "DataErasedDecimalProbe.lean", amount) == [digits],
        "decimal width verification changed",
    )
    parts = execute(tree, "DataErasedSubrangeProbe.lean", amount)
    prefix = (
        "73 format and writer goals, 14 added laws, 68 ordinary goals proved, "
        "18 matched returns, 54 matched limits and 14 rejected edits, "
        "68 false claims and 58 missing contexts rejected"
    )
    money = (
        "104 monetary obligations proved under 9 checked definitions, "
        "104 false claims, 82 missing contexts, 104 unsupported calls, "
        "9 changed definitions and 8 changed declarations rejected"
    )
    require(parts[-2:] == [prefix, money], "amount verification changed")
    limits = (
        "3 returns, 453 resource failures, 2 bounds errors "
        "and 1 invalid projection checked"
    )
    require(
        execute(tree, "DataErasedFailureProbe.lean", amount, prost) == [limits],
        "projection failure agreement changed",
    )
    forall = execute(
        tree,
        "DataErasedForallProbe.lean",
        universal,
        prost,
        branched,
        patterns,
        scoped,
        deep,
        finite,
        named,
        ordered,
    )
    assertions = (
        "13 goals proved, 2 verified entries, 10 matched returns, 30 matched limits, "
        "13 false claims, 10 missing contexts, 2 unsupported reads and 13 decoded edits rejected, "
        "44 proST rows, 16 nested goals proved with 5 matched returns, 15 limits, "
        "16 false claims, 14 stripped contexts and 10 decoded edits rejected, "
        "14 match goals proved with 5 matched returns, 15 limits, 14 false claims, "
        "12 stripped contexts and 11 decoded edits rejected, "
        "12 local goals proved with 5 matched returns, 15 limits, 12 false claims, "
        "10 stripped contexts and 10 decoded edits rejected, "
        "8 deep goals proved with 5 matched returns, 15 limits, 8 false claims, "
        "6 stripped contexts and 10 decoded edits rejected, "
        "9 finite match goals proved with 5 matched returns, 15 limits, 9 false claims, "
        "7 stripped contexts and 14 decoded edits rejected, "
        "11 named goals proved with 5 matched returns, 15 limits, 11 false claims, "
        "9 stripped contexts and 14 decoded edits rejected, "
        "13 mixed goals proved with 5 matched returns, 15 limits, 13 false claims, "
        "11 stripped contexts and 10 decoded edits rejected"
    )
    require(forall and forall[-1] == assertions, "universal assertion results changed")
    entries = execute(tree, "DataErasedOriginalProbe.lean", contracts)
    restored = (
        "10 goals proved, 3 entries, 11 matched returns, 33 matched limits, "
        "10 false claims, 9 missing contexts, 10 decoded edits, 2 bad bounds and a width change rejected"
    )
    require(entries and entries[-1] == restored, "original contract results changed")
    guarded = execute(tree, "DataErasedSafetyProbe.lean", limited)
    safety = (
        "4 recursive goals proved, 1064 matched returns, 7216 matched limits, "
        "4 false claims, 3 missing contexts, 6 decoded edits and a totality claim rejected"
    )
    require(guarded and guarded[-1] == safety, "recursive entry results changed")
    verified = (
        "2 whole programs, 15 function rows and 14 goals verified, "
        "19 evidence edits and 4 byte edits rejected"
    )
    require(
        execute(tree, "DataErasedEvidenceProbe.lean", contracts, limited) == [verified],
        "whole-program evidence replay changed",
    )
    stronger = execute(tree, "DataErasedDemandProbe.lean", demanded)
    checks = (
        "13 goals proved, 31 assumption sets rechecked, "
        "31 default rejections and 31 false assumption sets rejected"
    )
    require(stronger and stronger[-1] == checks, "assumption checks changed")
    branches = execute(tree, "DataErasedBranchProbe.lean", internal, switched)
    fork = (
        "22 branch goals proved, 10 matched returns, 30 matched limits, "
        "22 false claims, 16 missing contexts and 16 decoded edits rejected, "
        "28 assumption sets rechecked and 28 false sets rejected"
    )
    require(branches and branches[-1] == fork, "executable branch check changed")
    loops = execute(tree, "DataErasedLoopProbe.lean", repeated)
    counted = "9 loop goals, 7 matched returns and 21 matched limits"
    require(loops and loops[-1] == counted, "executable loop result changed")
    local_rows = execute(tree, "DataErasedNumberProbe.lean", bindings)
    local_cases = (
        "6 binding goals, 5 matched returns, 15 matched limits and 16 rejected edits"
    )
    require(
        local_rows and local_rows[-1] == local_cases, "ghost binding results changed"
    )
    arithmetic = execute(tree, "DataErasedDivideProbe.lean", division, divisor)
    nonzero = (
        "13 goals, 6 definedness checks, 8 returns, 24 limits, "
        "13 false claims, 5 missing premises and 4 unguarded programs rejected"
    )
    require(arithmetic and arithmetic[-1] == nonzero, "division results changed")
    transfer = execute(tree, "DataErasedTransferProbe.lean", applied, expression)
    uses = (
        "8 caller goals, 2 transferred laws, 8 matched returns, 8 limits, "
        "8 rejected maps, 6 rejected expressions and 4 rejected carriers"
    )
    require(transfer and transfer[-1] == uses, "declaration transfer changed")
    writers = execute(tree, "DataErasedLittleProbe.lean", prost)
    written = (
        "56 writer goals proved, 2 verified entries, 42 returns with exact bytes, 126 limits, "
        "56 false claims, 48 missing hypotheses, 8 contract edits, 2 changed definitions "
        "and a wrong divisor rejected"
    )
    require(writers and writers[-1] == written, "little-endian writer results changed")
    field = execute(tree, "DataErasedVarintProbe.lean", prost)
    caller = (
        "28 caller goals proved, 149 callee goals generated, 15 returns, 45 limits, "
        "28 false claims, 28 missing contexts, 2 missing contracts, 11 exchanged definitions "
        "and a wrong multiplier rejected"
    )
    require(field == [caller], "varint caller results changed")
    callees = execute(tree, "DataErasedVarintCompleteProbe.lean", prost)
    complete = (
        "149 callee goals proved, 177 total, 149 false claims, 137 missing contexts "
        "and 5 changed callees rejected with 5 changed returns"
    )
    require(callees and callees[-1] == complete, "varint callee results changed")
    api = (
        "36 exact writes, 72 matching reads, 3 permissive reads, 13 errors preserving "
        "the cursor, 372 limits and 10 contract or result edits rejected"
    )
    require(
        execute(tree, "DataErasedVarintPublicProbe.lean", prost) == [api],
        "varint public results changed",
    )
    require(
        rows
        + runtime[:-1]
        + interleaved[:-1]
        + table[:-1]
        + forall[:-1]
        + entries[:-1]
        + guarded[:-1]
        + stronger[:-1]
        + branches[:-1]
        + loops[:-1]
        + local_rows[:-1]
        + transfer[:-1]
        + writers[:-1]
        + callees[:-1]
        + parts[:-2]
        + arithmetic[:-1]
        == expected
        and len(expected) == 687,
        "ordered Ukehi obligations changed",
    )
    require(
        all(p.read_bytes() == data for p, data in files.items()), "changed Core bytes"
    )
    print(
        "630 Ukehi rows matched, 7 additional nested sites, 24 scalar goals proved, "
        "4 executions and 22 rejected edits"
    )
    print(summary)
    print(paired)
    print(signed)
    print(digits)
    print(prefix)
    print(money)
    print(limits)
    print(assertions)
    print(restored)
    print(safety)
    print(verified)
    print(checks)
    print(fork)
    print(counted)
    print(local_cases)
    print(nonzero)
    print(uses)
    print(written)
    print(caller)
    print(complete)
    print(api)
    if args.releases:
        release_proofs(
            tree,
            compiler,
            contracts,
            limited,
            internal,
            switched,
            repeated,
            bindings,
            divisor,
            fixture,
            nested,
            applied,
            expression,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work", type=Path, required=True, help="new disposable directory"
    )
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--compiler", type=Path, required=True, help="makotoc executable"
    )
    parser.add_argument(
        "--proof", type=Path, help="reuse trusted package objects from data_package.sh"
    )
    parser.add_argument(
        "--echo", type=Path, required=True, help="Windows echo canonical Core"
    )
    parser.add_argument(
        "--releases",
        action="store_true",
        help="also rebuild, verify and replay ten local unreviewed native releases (requires KAMOTSU)",
    )
    check(parser.parse_args())
