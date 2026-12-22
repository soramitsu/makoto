"""Bind 24 combined receipt identities and replay the first sixteen loan receipts."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile

import loan_machine as machine

loans, scalar, check = machine.loans, machine.scalar, machine.check
link = loans.link
obs, emit = link.obs, link.emit
NS = link.NS + ".Combined"
END = f"end {NS}\n"


def header(*imports):
    return link.header(*imports).replace("namespace " + link.NS, "namespace " + NS)


# Chaining hints for kernel reduction. Each side of each cut is proved from the bytes.
OFUDA_MID = (2078992054, 888164842, 198443451, 430866728, 339406090, 720107944, 3031316259, 3543879650)
CORE_MIDS = [
    (6967060, 128818309, 292997212, 3088805834, 2777206834, 3885429281, 2938251205, 1201716006),
    (1462368511, 2277633497, 3442432935, 2672698800, 2978711326, 2869995829, 1136909890, 1082209475),
    (2806220011, 3072859575, 3574881920, 1228965165, 3178125089, 1949891271, 2180310736, 1713571769),
]


def hashes(path, *, ofuda_mid=OFUDA_MID, core_mids=CORE_MIDS):
    raw = (path / "arith.ofuda").read_bytes()
    ofuda = header("BorrowCertIdentity") + f"def dataOfuda : Octets := {link.chunks(raw)}\n"
    ofuda += link.split("Ofuda", "ofuda", obs.tagged("ofuda", raw), 78, halfway=ofuda_mid)
    raw = (path / "core.json").read_bytes()
    key = obs.tagged("core", raw)
    final = [int(key[i:i+8], 16) for i in range(7, len(key), 8)]
    core = header("LoanRebaseChain", "BorrowCertIdentity") + f"""
def dataCore : Octets := {link.chunks(raw)}
def msgCore := frame "core" dataCore
def from0 := pad msgCore
def from1 := from0.drop (64*68)
def from2 := from1.drop (64*69)
def from3 := from2.drop (64*69)
def word1 : State := {link.state(core_mids[0])}
def word2 : State := {link.state(core_mids[1])}
def word3 : State := {link.state(core_mids[2])}
def word4 : State := {link.state(final)}
theorem cut1 : chain Makoto.S1.CoreVC.Native.SHA256.initial (from0.take (64*68)) = word1 :=
  by decide +kernel
theorem cut2 : chain word1 (from1.take (64*69)) = word2 := by decide +kernel
theorem cut3 : chain word2 (from2.take (64*69)) = word3 := by decide +kernel
theorem cut4 : chain word3 from3 = word4 := by decide +kernel
theorem reducedCore : chain Makoto.S1.CoreVC.Native.SHA256.initial (pad msgCore) = word4 :=
  through (xs := from0) (n := 68) (by decide +kernel) cut1
    (through (xs := from1) (n := 69) (by decide +kernel) cut2
      (through (xs := from2) (n := 69) (by decide +kernel) cut3 cut4))
theorem hashCore : Identity.hash "core" dataCore = some {link.quote(key)} := by
  change (digest msgCore).map Identity.spell = _
  rw [digest,if_neg (by decide +kernel),reducedCore]
  decide +kernel
"""
    return {"LoanRebaseOfuda": ofuda + END, "LoanRebaseCore": core + END}


def observe(path, harness):
    """Run the pinned production observer on a disposable source copy."""
    import subprocess
    import shutil
    check(obs.sha(harness) == obs.HARNESS, "changed native trace harness")
    traces = []
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for name in obs.SOURCES:
            dest = stage / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(path / dest.name, dest)
        shutil.copyfile(path / "Kamotsu.lock", stage / "Kamotsu.lock")
        for goal in obs.read(path / "arith.ofuda")["obligations"][:16]:
            raw = path / "arith.evidence" / obs.identity.file_key(goal["evidence"])
            result = stage / f"trace{len(traces)+1}.json"
            env = dict(os.environ, PATH=str(stage / "empty"), ELAN_HOME=str(stage / "absent"),
                       KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1", MAKOTO_AUDIT_PACKAGE=str(stage),
                       MAKOTO_AUDIT_GOAL=goal["id"], MAKOTO_AUDIT_EVIDENCE=str(raw),
                       MAKOTO_AUDIT_TRACE=str(result))
            p = subprocess.run([harness, "--ignored", "--exact", obs.mixed.dag.TEST],
                               cwd=stage, env=env, capture_output=True)
            check(p.returncode == 0, (p.stdout + p.stderr).decode()[-1600:])
            traces.append(json.loads(result.read_bytes()))
    check(obs.sha(harness) == obs.HARNESS, "trace harness changed while running")
    return traces


def compare(path, owner, traces, *, validator=None):
    import gzip
    import loan_counter
    release = (validator or loan_counter.validate)(path)
    old = owner / "certificate/observed/Index1"
    old_doc = obs.read(old / "arith.ofuda")
    new_doc = obs.read(path / "arith.ofuda")
    prior = json.loads(gzip.decompress((old / "observed.json.gz").read_bytes()))
    goals = obs.read(path / "inventory.json")["goals"][:16]
    check(obs.read(owner / "s1/nested-indices/Index1.inventory.json")["goals"] == goals,
          "changed binders, carriers, hypotheses, claims or order")
    definitions = (path / "definitions.txt").read_text()
    check(definitions == (link.chain.HERE / "Definitions.lean.inc").read_text() and
          old_doc["definitions"] == new_doc["definitions"] and old_doc["toolchain"] == new_doc["toolchain"],
          "changed definitions or toolchain")
    check(old_doc["base"] != new_doc["base"], "base did not change")
    rows, report = [], []
    for i, (g, t, prev, before, after) in enumerate(zip(
            goals, traces, prior, old_doc["obligations"], new_doc["obligations"][:16], strict=True), 1):
        check(after == dict(before, evidence=after["evidence"]), f"changed goal {i}")
        check(t == dict(prev, expected=dict(prev["expected"], base=new_doc["base"])),
              f"changed host trace, statement, weights, raw goal or signed matrices at {i}")

        def read(folder, receipt):
            data = (folder / "arith.evidence" / obs.identity.file_key(receipt["evidence"])).read_bytes()
            check(obs.tagged("evidence", data) == receipt["evidence"], f"wrong receipt {i}")
            return data

        first, second = read(old, before), read(path, after)
        check(second == obs.canonical(dict(json.loads(first), base=new_doc["base"])),
              f"rebase changed witness at {i}")
        row = obs.row(i, g, t, new_doc, second, definitions)
        rows.append(row)
        report.append(dict(id=g["id"], goal=g["digest"], source=sha256(g["statement"].encode()).hexdigest(),
                           old=before["evidence"], new=after["evidence"], bytes=len(second),
                           profile=row["cert"]["profile"], selector=row["cert"]["translation"],
                           prepared=row["cert"].get("prepared", False),
                           branches=len(row["calls"]), signed_rows=sum(map(len, row["matrices"])),
                           signed=sha256(obs.canonical(row["matrices"])).hexdigest(),
                           weights=sha256(obs.canonical(row["cert"]["weights"])).hexdigest(),
                           calls=sha256(obs.canonical(row["calls"])).hexdigest()))
    return rows, new_doc, dict(release=release, old=obs.tagged("ofuda", (old / "arith.ofuda").read_bytes()),
                               old_base=old_doc["base"], new_base=new_doc["base"], rows=report,
                               harness=obs.HARNESS, traces=sha256(obs.canonical(traces)).hexdigest())


def file_proofs(rows, doc):
    ids = ",\n  ".join(emit.expected(row) for row in rows)
    files = ",\n  ".join(emit.ARR(map(str, row["data"])) for row in rows)
    parts = [header("LoanRebase", "BorrowCertSigned"), f"""
open FieldSlice Demo
def base : Bytes := {obs.mixed.digest(doc['base'])}
def identities : Bundle Expected := ⟨
  {ids}⟩
def files : Bundle Bytes := ⟨
  {files}⟩
"""]
    names = []
    for i, row in enumerate(rows, 1):
        e, b = f"identities.g{i}", f"files.g{i}"
        if i in obs.SLICES:
            flag = "false" if i == 9 else "true"
            site, mode, profile = ".slice " + flag, "slice", "sliceProfile"
            proof = f"(R := sliceRoute) (g := some (5,Bounds.branches {flag} 6))"
        else:
            leaf = emit.LEAVES[i-1].format(k=1)
            site, mode, profile = ".ordinary " + leaf, "ordinary", "plainProfile"
            proof = f"(R := route) (g := {leaf})"
        signed = emit.ARR(emit.ARR(emit.ARR(map(str, r)) for r in m) for m in row["matrices"])
        calls = emit.ARR(f".invoke {emit.ARR(map(str, c['cells']))} {emit.ARR(map(str, c['weights']))} "
                         f"{c['columns']}" for c in row["calls"])
        parts.append(f"""
def log{i} : Observation :=
  ⟨{{ witness{i} with toExpected := Index1.identities.g{i} }},{site},{signed},{calls}⟩
theorem canonical{i} : EvidenceWire.canonical (log{i}.current {e}) = some {b} :=
  canonicalOfData (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rotate{i} : Rebased base Index1.files.g{i} {b} {e} log{i} :=
  ⟨Index1.decoded{i},rfl,
   EvidenceRoundtrip.read_canonical _ _ rfl rfl canonical{i},canonical{i},{profile},
   rows{i},host{i},runRebind {proof} (c := witness{i}) {e} ran{i}⟩
theorem accepted{i} : {emit.replay(i,1,e,b)} = some () :=
  rotate{i}.{mode} rfl
""")
        names.extend([f"canonical{i}", f"rotate{i}", f"accepted{i}"])
    order = range(1, 17)
    statements = " ∧\n".join(f'({r["goal"]["statement"]})' for r in rows)
    parts.append(f"""
def logs : Bundle Observation := ⟨{','.join(f'log{i}' for i in order)}⟩
theorem issued : Issued 1 identities files := ⟨{','.join(f'accepted{i}' for i in order)}⟩
def actualInventory : Prop :=
{statements}
theorem sameInventory : actualInventory = Index1.actualInventory := rfl
theorem closed : Claims.Obligations 1 := checked issued
theorem original : actualInventory := sameInventory.symm ▸ (Index1.exactInventory.symm ▸ closed)
""")
    return "".join(parts) + END, names + ["issued", "sameInventory", "closed", "original"]


def ledger(doc):
    q = link.quote
    tool, rows = doc["toolchain"], doc["obligations"]
    triples = emit.ARR(f'({q(r["id"])},{q(r["goal"])},{q(r["evidence"])})' for r in rows)
    block = obs.canonical(dict(definitions=doc["definitions"], goals=[[r["id"], r["goal"]] for r in rows],
                               kernel=tool["build"], prelude=tool["prelude"], support=[]))
    pairs = list(doc.items())
    i = list(doc).index("obligations")
    pieces = [("Pre", dict(pairs[:i])), ("Front", rows[:12]), ("Back", rows[12:]), ("Post", dict(pairs[i+1:]))]
    code = header("LoanRebase", "LoanRebaseOfuda")
    code += "".join(link.fragment("", name, fields) for name, fields in pieces)
    return code + f"""
def tree : J := Encoding.tree fragPre fragFront fragBack fragPost
def manifest : Identity.Manifest :=
  ⟨{q(doc["core"])},{q(doc["definitions"])},{q(tool["prelude"])},
   {q(tool["build"])},{q(doc["base"])},{triples}⟩
theorem ofudaBytes : CoreBytes.encode 64 tree = some (Identity.pack dataOfuda) := by
  unfold tree
  rw [Encoding.assemble encodePre encodeFront encodeBack encodePost]
  decide +kernel
theorem readManifest : receive tree = some manifest := by core_refl
theorem projected : CoreBytes.Projected (Identity.pack dataOfuda) receive manifest :=
  ⟨64,tree,ofudaBytes,readManifest⟩

def dataBase : Octets := {link.chunks(block)}
theorem orderedBase : Identity.base manifest = dataBase := by decide +kernel
theorem hashBase : Identity.hash "base" (Identity.base manifest) = some manifest.base := by
  rw [orderedBase]
  decide +kernel
""" + END


def witness(i):
    return f"files.g{i}" if i <= 16 else f"file{i}"


def cert(i):
    return f"(log{i}.current identities.g{i})" if i <= 16 else f"scalar{i}"


def suffix_files(path, doc, goals, *, total=24):
    parts = [header("LoanRebaseFiles")]
    for i in range(17, total + 1):
        receipt = doc["obligations"][i-1]
        raw = (path / "arith.evidence" / obs.identity.file_key(receipt["evidence"])).read_bytes()
        c = json.loads(raw)
        check(c == dict(base=doc["base"], id=receipt["id"], goal=receipt["goal"],
                        profile=obs.identity.PROFILE_4, translation="direct", weights=c["weights"]),
              f"unexpected scalar witness {i}")
        key = emit.expected(dict(goal=goals[i-1], cert=c))
        weights = emit.ARR(emit.ARR(map(str, ws)) for ws in c["weights"])
        parts.append(f"""
def file{i} : Bytes := {emit.ARR(map(str, raw))}
def scalar{i} : Cert := ⟨{key},.direct,[],[],[],{weights},false⟩
theorem canonical{i} : EvidenceWire.canonical scalar{i} = some file{i} :=
  canonicalOfData (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem decoded{i} : EvidenceRead.read file{i} = some scalar{i} :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl canonical{i}
""")
    indices = range(1, total + 1)
    reads = ",".join(f"rotate{i}.after" if i <= 16 else f"decoded{i}" for i in indices)
    canonical = ",".join(f"canonical{i}" for i in indices)
    parts.append(f"""
def evidence : List Bytes := {emit.ARR(map(witness,indices))}
def certificates : List Cert := {emit.ARR(map(cert,indices))}
theorem decoded : evidence.map EvidenceRead.read = certificates.map some := by
  simp only [evidence,certificates,List.map_cons,List.map_nil,{reads}]
theorem encoded : certificates.map EvidenceWire.canonical = evidence.map some := by
  simp only [evidence,certificates,List.map_cons,List.map_nil,{canonical}]
""")
    return "".join(parts) + END


def tags(doc):
    modules = {}
    total = len(doc["obligations"])
    for part in range((total+7)//8):
        code = header("LoanRebaseSuffix" if part >= 2 else "LoanRebaseFiles")
        for i in range(part*8+1,min(part*8+9,total+1)):
            key = doc["obligations"][i-1]["evidence"]
            code += (f'theorem tag{i} : Identity.hash "evidence" {witness(i)} =\n'
                     f'    some {link.quote(key)} := by decide +kernel\n')
        modules["LoanRebaseTags" + str(part)] = code + END
    return modules


def tail_goals(doc, goals):
    modules, names = {}, []
    for i in range(17, len(goals)+1):
        src, ns = link.goal_module(doc, goals[i-1], 1, i, "")
        src = src.replace("namespace " + link.NS, "namespace " + NS)
        modules["LoanRebaseGoal" + str(i)] = src.removesuffix(link.END) + END
        names.extend(ns)
    return modules, names


def input_proofs(path, goals):
    total = len(goals)
    quote, arr = link.quote, emit.ARR
    tail = range(17, total + 1)
    source = arr(f'({quote(g["id"])},{quote(g["statement"])})' for g in goals)
    pairs = arr(f'({quote(goals[i-1]["id"])},textGoal{i})' for i in tail)
    hashes = arr(f'({quote(goals[i-1]["id"])},Identity.hash "goal" (Identity.goal goalFields textGoal{i}))'
                 for i in tail)
    tags_all = ",".join(f"tag{i}" for i in range(1,total+1))
    rewrites = ",".join(f"originalGoal{i}" for i in tail)
    reductions = ",".join(f"checkedGoal{i}" for i in tail)
    raw = (path / "core.json").read_bytes()
    label = obs.tagged("ofuda", (path / "arith.ofuda").read_bytes())
    code = header("LoanRebaseLedger", "LoanRebaseCore", "BorrowCertBound1",
                  *(f"LoanRebaseGoal{i}" for i in tail), *(f"LoanRebaseTags{i}" for i in range((total+7)//8)))
    code += f"""
def packedCore : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
theorem packed : Identity.pack dataCore = packedCore := by decide +kernel

def source : List (String × String) := {source}
def input : Identity.Input :=
  ⟨dataCore,definitionsData,preludeData,source,evidence⟩
def packet : Packet := ⟨dataOfuda,{quote(label)},input,manifest⟩
theorem sourceText : source = source1 ++ {pairs} := by
  rw [{rewrites}]
  rfl

theorem recomputed : Identity.computed input manifest = Identity.listed manifest := by
  change source.map (fun (name,s) => (name,Identity.hash "goal" (Identity.goal goalFields s))) = _
  rw [sourceText,List.map_append]
  have inherited :
      source1.map (fun (name,s) => (name,Identity.hash "goal" (Identity.goal goalFields s))) =
      Identity.listed manifest1 := recomputed1
  rw [inherited]
  change Identity.listed manifest1 ++ {hashes} = _
  rw [{reductions}]
  rfl

theorem named : evidence.map (Identity.hash "evidence") = Identity.fileKeys manifest := by
  simp only [evidence,List.map_cons,List.map_nil,{tags_all}]
  rfl

theorem claimed : certificates.map (fun c => (c.id,some (Identity.spell c.goal))) =
    Identity.listed manifest := by decide +kernel

theorem ordered : certificates.map (fun c => Identity.spell c.base) =
    List.replicate {total} manifest.base := by decide +kernel

theorem rebased : Identity.spell base = manifest.base ∧ manifest.base ≠ manifest1.base :=
  by decide +kernel

def Aligned (i : Nat) :=
  ∃ old file c o,
    (Identity.ordered Index1.files)[i]? = some old ∧ evidence[i]? = some file ∧
    certificates[i]? = some c ∧ (Identity.ordered logs)[i]? = some o ∧
    Rebased base old file c.toExpected o ∧ c = o.current c.toExpected ∧ old ≠ file ∧
    base ≠ o.previous.base

theorem align : ∀ i : Nat, i < 16 → Aligned i
"""
    for i in range(1, 17):
        code += f"""  | {i-1}, _ => ⟨Index1.files.g{i},files.g{i},{cert(i)},log{i},rfl,rfl,rfl,rfl,
      rotate{i},rfl,rotate{i}.distinct (by decide +kernel),by decide +kernel⟩
"""
    code += "  | n+16, small => by omega\n"
    return code + END


def controls(rows, doc, traces, old):
    from copy import deepcopy
    rejected = []

    def reject(name, i, mutate):
        trace = deepcopy(traces[i-1])
        cert = deepcopy(rows[i-1]["cert"])
        mutate(trace, cert)
        try:
            obs.row(i, rows[i-1]["goal"], trace, doc, obs.canonical(cert), traces[i-1]["definitions"])
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError(f"missed control {name}")

    reject("stale-base", 1, lambda t, c: c.update(base=old))
    reject("changed-claim", 8, lambda t, c: t["goal"].update(claim="False"))
    reject("changed-weight", 8, lambda t, c: c["weights"][0].__setitem__(0, 2))
    reject("changed-sign", 8, lambda t, c: t["branches"][0][0].__setitem__(0, "1"))
    reject("changed-call", 8, lambda t, c: t["calls"][0]["cells"].__setitem__(0, 0))
    reject("wrong-profile", 9, lambda t, c: c.update(profile=obs.identity.PROFILE_4))
    reject("wrong-preparation", 10, lambda t, c: c.pop("prepared"))
    reject("wrong-selector", 12, lambda t, c: c.update(translation="bounds"))
    reject("wrong-file", 16, lambda t, c: c.update(rows[14]["cert"]))
    return rejected


HAND = ("LoanRebase", "LoanRebaseChain", "LoanRebaseBound")
TARGETS = ("joined", "through", "Rebased.ordinary", "Rebased.slice", "Rebased.shared",
           "Rebased.distinct", "hashCore", "hashOfuda", "projected", "hashBase", "orderedBase",
           "decoded", "encoded", "sourceText", "packed", "recomputed", "named", "claimed", "ordered",
           "rebased", "align", "position", "profiles", "certified", "stale", "loanAt", "unique", "bound",
           "baseFromStatements", "baseFromReceipts", "retained")


def parent(owner):
    cases, imports = loans.prior(owner)
    stages, names = link.stages(owner, cases)
    loans.closed(stages, imports)
    loans.check_report(owner, owner / "certificate-link", cases, stages, names, False)
    all_sources = {name: source for group in (*imports, *stages.values()) for name, source in group.items()}
    return machine.closure(all_sources, ("BorrowCertPosition", "BorrowCertBound1"))


def extension(path, owner, traces):
    rows, doc, production = compare(path, owner, traces)
    goals = obs.read(path / "inventory.json")["goals"]
    files, proof_names = file_proofs(rows, doc)
    goal_modules, goal_names = tail_goals(doc, goals)
    new = {name: (machine.HERE / f"{name}.lean").read_text() for name in HAND}
    new.update(**hashes(path), **goal_modules, **tags(doc), LoanRebaseFiles=files,
               LoanRebaseSuffix=suffix_files(path, doc, goals), LoanRebaseLedger=ledger(doc),
               LoanRebaseInputs=input_proofs(path, goals))
    keys = [*TARGETS, *proof_names, *goal_names, *(f"decoded{i}" for i in range(17,25)),
            *(f"tag{i}" for i in range(1,25))]
    audit = scalar.verified.theorem_audit(sorted(new), [NS + "." + k for k in keys], ["LoanRebaseBound"])
    production["controls"] = controls(rows, doc, traces, production["old_base"])
    production["program"] = {file: obs.sha(path / file) for file in
                             ("main.mkt", "main.spec.mkt", "inventory.json", "core.json", "arith.ofuda",
                              "Kamotsu.toml", "Kamotsu.lock", "definitions.txt")}
    production["names"] = [r["id"] for r in doc["obligations"]]
    production["all_goals"] = [r["goal"] for r in doc["obligations"]]
    production["all_evidence"] = [r["evidence"] for r in doc["obligations"]]
    return new, audit, production


def projection(path, owner, traces):
    prior = parent(owner)
    new, audit, production = extension(path, owner, traces)
    check(not prior.keys() & new.keys(), "parent shadowed by extension")
    combined = {**prior, **new}
    check(machine.closure(combined, ["LoanRebaseBound"]).keys() == combined.keys(), "wrong closure")
    inputs = dict(prior=machine.digests(prior), extension=machine.digests(new), production=production,
                  audit=sha256(audit.encode()).hexdigest())
    return prior, new, audit, inputs


def summary(inputs, replay, assumptions):
    check(set(replay) == set(inputs["extension"]) and all(lines == [] for lines in replay.values()),
          "different Lean replay or diagnostics")
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited ") and
          assumptions[0].endswith(" theorem declarations."), "unexpected assumption report")
    return scalar.canonical(dict(inputs=inputs, replay=replay, assumptions=assumptions))


PIN = "8af8d384143fd1c9d359d923f0bf6c1b06f678c42f6dd022704f0466a062c417"


def main():
    import gzip
    import subprocess
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path,
                        help="parent bundle containing ownership/ or the ownership packet itself")
    parser.add_argument("--combined", required=True, type=Path)
    parser.add_argument("--observed", required=True, type=Path,
                        help="the 16 archived native traces, or a fresh output path with --harness")
    parser.add_argument("--harness", type=Path, help="observe production once per receipt")
    parser.add_argument("--checked-dependencies", type=Path, action="append",
                        help="reuse previously checked parent objects after matching the sources")
    parser.add_argument("--emit", type=Path, help="also write all matching sources into a new directory")
    result = parser.add_mutually_exclusive_group(required=True)
    result.add_argument("--report", type=Path, help="fresh report path for a Lean replay")
    result.add_argument("--check-report", type=Path, help="verify a pinned report without executing Lean")
    args = parser.parse_args()
    path, owner = args.combined.resolve(), args.bundle.resolve()
    if (owner / "ownership").is_dir():
        owner /= "ownership"
    check(not (args.check_report and (args.harness or args.checked_dependencies)),
          "an offline check cannot use a harness or external objects")
    check(not args.report or not args.report.exists(), "choose a fresh report")
    check(not args.harness or not args.observed.exists(), "choose a fresh trace archive")
    if args.harness:
        import loan_counter
        loan_counter.validate(path)
        traces = observe(path, args.harness.resolve())
    else:
        traces = json.loads(gzip.decompress(args.observed.read_bytes()))
    prior, new, audit, inputs = projection(path, owner, traces)
    if args.harness:
        with args.observed.open("xb") as output:
            output.write(gzip.compress(obs.canonical(traces), mtime=0))
    print(f"Matched {len(prior)} parent sources, {len(new)} proof modules, 24 statement and witness "
          "identities, 16 rebased observations and 9 controls.", flush=True)
    if args.emit:
        args.emit.mkdir()
        for name, code in {**prior, **new}.items():
            dest = args.emit / loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
        (args.emit / "LoanRebaseAudit.lean").write_text(audit)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest() == PIN, "changed report")
        report = json.loads(raw)
        check(summary(inputs, report["replay"], report["assumptions"]) == raw,
              "changed proof, release, traces or replay")
        print("Reproduced the recorded observations and proof sources without Lean.")
        return
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-rebase-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(tree, args.checked_dependencies, prior)
            print("Reusing previously checked parent objects.", flush=True)
        else:
            machine.replay(tree, prior, 1)
        replay = machine.replay(tree, new, 1)
        assumptions = machine.execute(tree, ["--stdin"], audit)
    raw = summary(inputs, replay, assumptions)
    with args.report.open("xb") as output:
        output.write(raw)
    print(assumptions[0], "Replay report", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
