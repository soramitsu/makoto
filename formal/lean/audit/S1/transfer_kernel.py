"""Kernel-check all 20 function receipts of the Windows transfer package.

Run data_package.py first and pass its trusted work directory via --checked.
Supply the same --transfer ZIP and --core JSON. The proof generator uses the
archived example identifiers for comparison. It proves the four examples by
evaluating their decoded scalar contracts, independently of their witnesses.
TransferComplete.lean checks the same predicate as DataPackageFilesVM.lean.

Use a new --work directory. Each job starts a separate Lean process for a
module, then leanchecker. Allow 15 GB per concurrent kernel reduction and
additional space for the operating system. Use --reuse only with a trusted
previous transfer_kernel.py work directory.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import argparse
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile

import data_package as pkg
import data_cert as cert
from data_cert import check, group, kind, one, span, spelled, word

SPACE = cert.SPACE + "Transfer"
HEADER = f"""
namespace {SPACE}
open Schema NativeProof
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
"""
END = f"\nend {SPACE}\n"


def maybe(x, render=str):
    return "none" if x is None else f"(some {render(x)})"


def spec(x):
    if x["kind"] == "Result":
        inner = ".Result"
    else:
        k, v = one(x["kind"])
        arg = {"Bool": lambda: word(v), "Local": lambda: str(v), "Int": lambda: spelled(v),
               "IntMax": lambda: "." + v, "Lift": lambda: spec(v), "Old": lambda: spec(v),
               "Not": lambda: spec(v), "Binary": lambda: f".{v[0]} {spec(v[1])} {spec(v[2])}"}[k]()
        inner = f"(.{k} {arg})"
    return f"⟨{inner},{kind(x['ty'])},{span(x['span'])}⟩"


def example(e):
    args = group(f"⟨{spec(a['before'])},{maybe(a['after'], spec)}⟩" for a in e["args"])
    return (f"⟨⟨{spelled(e['name']['module'])},{spelled(e['name']['name'])}⟩,{e['callee']},{args},"
            f"{maybe(e['outcome'], spec)},{word(e['positive'])},{span(e['span'])}⟩")


def operand(o):
    match o:
        case {"Const": {"Bool": b}}:
            return f"(.Const (.Bool {word(b)}))"
        case {"Const": {"Bytes": xs}}:
            return f"(.Const (.Bytes {cert.rows(xs)}))"
        case _:
            return cert.operand(o)


def place(p):
    check(p["proj"] == [], "projection")
    return f"⟨{p['local']},[]⟩"


def arg(x):
    k, v = one(x)
    return f"(.{k} {operand(v) if k == 'Value' else place(v)})"


def block(xs):
    return group(map(statement, xs), ",\n  ")


def statement(x):
    k, v = one(x["kind"])
    if k == "Let" and "Load" in v["rv"]:
        inner = f".Let {v['dst']} (.Load {place(v['rv']['Load'])})"
    elif k == "Return":
        inner = ".Return " + maybe(v["value"], operand)
    elif k == "Call":
        inner = f".Call {maybe(v['dst'])} (.Fn {v['callee']['Fn']}) {group(map(arg, v['args']))} []"
    elif k == "If":
        inner = f".If {operand(v['cond'])} {block(v['then_block'])} {block(v['else_block'])}"
    elif k == "Ghost":
        a = v["Assert"]
        inner = f".Ghost (.Assert {spec(a['prop'])} .{a['hint']})"
    else:
        return cert.statement(x, "")
    return f"⟨{inner},{x['site']},{span(x['span'])}⟩"


def function(f):
    def clauses(xs):
        return group(f"⟨{spec(c['prop'])},.{c['origin']},{span(c['span'])}⟩" for c in xs)
    params = group(f"⟨{a['local']},.{a['mode']}⟩" for a in f["params"])
    intrinsic = maybe(f["intrinsic"], lambda s: "." + s)
    effects = group("." + e for e in f["effects"])
    return (f"⟨⟨{spelled(f['name']['module'])},{spelled(f['name']['name'])}⟩,{word(f['public'])},{word(f['test'])},"
            f"false,false,[],{params},{kind(f['ret'])},{group(map(cert.local, f['locals']))},"
            f"{clauses(f['requires'])},{clauses(f['ensures'])},none,[],{effects},"
            f"{maybe(f['body'], block)},{intrinsic},false,{span(f['span'])}⟩")


def data(raw):
    c = json.loads(raw)
    fns = group(map(function, c["fns"]), ",\n  ")
    examples = group(map(example, c["examples"]), ",\n  ")
    text = "import DataPackageFiles\n" + HEADER + f"""
def core : Bytes := Steps.{cert.packed(raw)}
def program : Program := ⟨"transfer",{group(map(spelled, c['files']))},[],[],[],[],{fns},{examples},{maybe(c['entry'])}⟩
"""
    return text + END


def decode():
    return "import TransferData\n" + HEADER + """
theorem decodedAll : decodeAll core = some program := by evaluate
""" + END


def proposals(path, lines):
    rows = {}
    check(len(lines) == 60, "question count")
    for k in range(0, len(lines), 3):
        i, j, width = map(int, lines[k].split())
        question = lines[k+1]
        matrices = json.loads(lines[k+2])
        file = (path / f"{i}.{j}.cert").read_bytes()
        receipt = json.loads(file)
        check(receipt["translation"] == "direct" and receipt["profile"] == "makoto-linear/3", "wrong profile")
        xs = []
        for m, ws in zip(matrices, receipt["weights"], strict=True):
            check(set(ws) <= {0, 1}, "non-unit weight")
            small = [r for r, w in zip(m, ws, strict=True) if w]
            check(small, "empty branch")
            xs.append(small)
        rows[f"{i}_{j}"] = (width, question, matrices, file, receipt, xs)
    return rows


def matrix(m):
    return group(cert.rows(row) for row in m)


def calls(rows):
    ms = {}
    for _, _, _, _, _, xs in rows.values():
        for x in xs:
            ms.setdefault(matrix(x), len(x) * len(x[0]))
    return {m: f"TransferCall{i:02d}" for i, m in enumerate(sorted(ms, key=ms.get, reverse=True))}


def call(name, m):
    return "import DataCertSteps\n" + HEADER + f"""
def {name} : EvidenceReplay.Matrix := {m}
theorem {name}_invoked : MixedReceipt.invoke Steps.checker 300000 {name}
    (List.replicate {name}.length 1) = true := by decide +kernel
""" + END


def entry(k, r):
    width, question, matrices, file, receipt, _ = r
    matrix_source = group(map(matrix, matrices))
    ws = group(map(cert.rows, receipt["weights"]))
    return f"""
def rec{k} : Receipt :=
  ⟨⟨{question},
   {spelled(receipt["id"])}, Steps.{cert.tag(receipt["goal"])}, {ws},
   {matrix_source}⟩,
   Steps.{cert.tag(receipt["base"])}, Steps.{cert.packed(file)}, {width}⟩
"""


def inputs(i, keys, rows):
    texts = "".join(entry(k, rows[k]) for k in keys)
    values = group("rec" + k for k in keys)
    return "import TransferKernel\n" + HEADER + texts + f"""
def receipts{i} : List Receipt := {values}
""" + END


def asked(i):
    hint = U64 if i in (6, 9) else ""
    return f"import TransferData\nimport TransferInputs{i}\n" + HEADER + hint + f"""
def fn{i} : Func := program.fns[{i}]
theorem asked{i} : ∃ gs, goals program fn{i} = some gs ∧
    gs.map ask = receipts{i}.map Receipt.asked := by
  obtain ⟨gs,made⟩ : ∃ gs, goals program fn{i} = some gs := Option.isSome_iff_exists.mp (by cbv)
  refine ⟨gs,made,?_⟩
  cbv at made
  cases made
  evaluate
""" + END


def proof(k, r, names):
    i = k.split("_")[0]
    names = [names[matrix(m)] for m in r[-1]]
    imports = "".join(f"import {name}\n" for name in dict.fromkeys(names))
    branches = "".join(f"List.forall_mem_cons.mpr ⟨via (b := {name}) (by decide +kernel) {name}_invoked,"
                       for name in names) + "nofun" + "⟩" * len(names)
    return f"import TransferInputs{i}\n" + imports + HEADER + f"""
theorem good{k} : rec{k}.Good := by
  refine ⟨by decide +kernel, rfl, rfl, ?_, by decide, rfl, ?_⟩
  · decide +kernel
  · exact {branches}
""" + END


U64 = """
@[cbv_eval] private theorem parseU64 : "18446744073709551615".toInt? = some 18446744073709551615 :=
  Int.toInt?_repr 18446744073709551615
"""


def controls():
    return "import TransferData\n" + HEADER + U64 + """
theorem accepted : Calls.accepts handed program = true := by cbv
theorem acyclic : layered program = true := by cbv
""" + END


def examples():
    return "import TransferData\nimport DataScalarExamples\n" + HEADER + """
theorem examples : ExampleGoals.Scalar.declarations program = true := by cbv

#print axioms examples
""" + END


def finish(counts):
    keys = [f"{i}_{j}" for i, count in enumerate(counts) for j in range(count)]
    imports = ["DataExampleFiles", "TransferStatic", "TransferExamples", "TransferFull"]
    imports += [f"TransferAsked{i}" for i in range(5, 10)]
    imports += ["TransferProof" + k for k in keys]
    text = "".join(f"import {m}\n" for m in imports) + HEADER
    names = []
    for i in range(5, 10):
        good = "".join(f"List.forall_mem_cons.mpr ⟨good{i}_{j}," for j in range(counts[i]))
        good += "nofun" + "⟩" * counts[i]
        term = f"Package.function Package.files program fn{i} (receipts{i}.map Receipt.bytes)"
        names.append(term)
        text += f"""
theorem row{i} : {term} = true := by
  letI : Meaning := ⟨fun _ _ => .int 0,fun _ _ => True⟩
  exact function rfl ({good}) asked{i}
"""
    table = group(["[]"] * 5 + [f"receipts{i}.map Receipt.bytes" for i in range(5, 10)])
    chain = " && (\n    ".join(names) + " && true" + ")" * (len(names) - 1)
    text += f"""
def table : List (List Bytes) := {table}

theorem allRows : Package.table Package.files program table = true := by
  change ({chain}) = true
  rw [row5,row6,row7,row8,row9]
  rfl

theorem verified : Package.verifyFiles core table = some program := by
  rw [Package.filesEq]
  have read : decodeAt (core.length+1) core = some program := decodedAll
  simp [Package.verify,Package.verifyAt,read,accepted,acyclic,allRows,guard]

theorem checked : ExampleGoals.Scalar.verifyFiles core table = some program := by
  simp [ExampleGoals.Scalar.verifyFiles,verified,examples,guard]

theorem complete [Meaning] :
    (∀ q, Represents core q ↔ q = program) ∧ Package.Correct program ∧
    ExampleGoals.Scalar.Verified program ∧ program.specFns = [] ∧ program.lemmas = [] :=
  ExampleGoals.Scalar.filesCorrect checked

theorem missingRow : Package.table Package.files program table.tail = false := by rfl
theorem malformed (g : Obligation) : Package.files.check [] g = false := by rfl

#print axioms complete
"""
    return text + END

HERE = Path(__file__).resolve().parent
CORE = "sha256:127b9e2fabf33b4fd471863e6f8287998ce99796ec628f35faa44f8195776b04"


def parents():
    return cert.machine.closure(pkg.sources(), ["DataExampleFiles"])


def generate(tree, raw, counts):
    """The probe only proposes the data. Kernel proofs require all of it to match."""
    path = tree / "TransferProbe.lean"
    path.write_bytes((HERE / path.name).read_bytes())
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    p = subprocess.run(["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec lean "$@"', "lean",
                        "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run", path.name, "transfer"],
                       cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(p.returncode == 0, f"question export failed: {p.stdout[-900:]}")
    lines = p.stdout.splitlines()
    rows = proposals(tree / "transfer", lines)
    check(list(rows) == [f"{i}_{j}" for i, count in enumerate(counts) for j in range(count)], "receipt order")
    names = calls(rows)
    modules = {
        "TransferKernel": (HERE / "TransferKernel.lean").read_text(encoding="utf-8"),
        "TransferData": data(raw),
        "TransferFull": decode(),
        "TransferStatic": controls(),
        "TransferExamples": examples(),
    }
    for i in range(5, 10):
        keys = [f"{i}_{j}" for j in range(counts[i])]
        modules[f"TransferInputs{i}"] = inputs(i, keys, rows)
        modules[f"TransferAsked{i}"] = asked(i)
    for m, name in names.items():
        modules[name] = call(name, m)
    for k, r in rows.items():
        modules["TransferProof" + k] = proof(k, r, names)
    modules["TransferComplete"] = finish(counts)
    return modules, dict(branches=sum(len(r[-1]) for r in rows.values()), calls=len(names))


def build(tree, name):
    print("Checking", name, flush=True)
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    commands = [["lean", "-j1", "-s131072", "-M15000", "-DwarningAsError=true", "-o",
                 name + ".olean", name + ".lean"], ["leanchecker", name]]
    log = []
    for command in commands:
        p = subprocess.run(command, cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(p.returncode == 0, f"{name} failed in {command[0]} ({p.returncode})\n{p.stdout[-1800:]}")
        log.extend(p.stdout.splitlines())
    return log


def verify(tree, prior, modules, reuse, jobs):
    sources = {**prior, **modules}

    @cache
    def matches(name):
        path = reuse / (name.replace(".", "/") + ".lean")
        return (path.is_file() and path.with_suffix(".olean").is_file()
                and path.read_text(encoding="utf-8") == sources[name]
                and all(matches(parent) for parent in cert.machine.scalar.imports(sources[name])))

    graph, logs = {}, {}
    for name, source in modules.items():
        if name != "TransferComplete" and reuse and matches(name):
            cert.machine.load_dependencies(tree, [reuse], {name: source})
            logs[name] = ["previously checked"]
        else:
            (tree / (name + ".lean")).write_text(source, encoding="utf-8")
            graph[name] = cert.machine.scalar.imports(source)
    order = TopologicalSorter({n: [p for p in ps if p in graph] for n, ps in graph.items()})
    order.prepare()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                running[pool.submit(build, tree, name)] = name
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(task)
                logs[name] = task.result()
                order.done(name)

    audit_modules = [m for m in modules if m != "TransferData" and not m.startswith("TransferInputs")]
    targets = ["decodedAll", "function", "examples", "allRows", "verified", "checked", "complete", "missingRow", "malformed"]
    audit = cert.machine.scalar.verified.theorem_audit(audit_modules, [SPACE + "." + key for key in targets],
                                                        ["TransferComplete"])
    checked = cert.machine.execute(tree, ["--stdin"], audit)
    check(len(checked) == 1 and checked[0].startswith("Audited "), "theorem dependency audit")
    return logs, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for generated proofs")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py work directory")
    parser.add_argument("--transfer", type=Path, required=True, help="Windows transfer.zip")
    parser.add_argument("--core", type=Path, required=True, help="canonical transfer.json for this release")
    parser.add_argument("--reuse", type=Path, help="trusted transfer proof cache with matching import closure")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    args = parser.parse_args()
    tree = args.work.resolve()
    tree.mkdir()
    raw = args.core.read_bytes()
    check(cert.identity.tagged("core", raw) == CORE, "different transfer program")
    with ZipFile(args.transfer) as bundle:
        release = pkg.transfer_inputs(tree / "transfer", raw, bundle)
    check(release["counts"] == [0, 0, 0, 0, 0, 0, 1, 2, 2, 15], "different receipt counts")
    prior = parents()
    cert.machine.load_dependencies(tree, [args.checked.resolve()], prior)
    modules, arithmetic = generate(tree, raw, release["counts"])
    logs, checked = verify(tree, prior, modules, args.reuse, args.jobs)
    check(parents() == prior and all((tree / (n + ".lean")).read_text(encoding="utf-8") == text
                                     for n, text in modules.items()), "changed proof sources")
    report = dict(transfer=release, arithmetic=arithmetic, replay=logs, audit=checked,
                  inputs=cert.machine.digests({**prior, **modules}),
                  probe=cert.digest((tree / "TransferProbe.lean").read_bytes()))
    (tree / "report.json").write_bytes(cert.machine.scalar.canonical(report))
    print(checked[0], "Verified all five function bodies, 20 direct receipts and four scalar examples.")


if __name__ == "__main__":
    main()
