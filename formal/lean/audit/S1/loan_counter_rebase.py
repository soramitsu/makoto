"""Replay the combined loan receipts, scalar projections and stack proofs."""
from argparse import ArgumentParser
from copy import deepcopy
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
import shutil
import subprocess

import loan_counter as counter

import loan_machine as machine

loans, scalar, check = machine.loans, machine.scalar, machine.check
link = loans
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


def observe(path, harness, *, suffix=False):
    """Run the pinned production observer on a disposable source copy."""
    check(obs.sha(harness) == obs.HARNESS, "changed native trace harness")
    traces = []
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for name in obs.SOURCES:
            dest = stage / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(path / dest.name, dest)
        shutil.copyfile(path / "Kamotsu.lock", stage / "Kamotsu.lock")
        entries = obs.read(path / "arith.ofuda")["obligations"]
        for goal in (entries[16:] if suffix else entries[:16]):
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
    release = (validator or counter.validate)(path)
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
    stages, names = link.generate_stages(owner, cases)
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


# Reuse the release inventory and signed-call decoder. The independent
# scalar traces are the reference for projection, never the source of
# weights for the combined proof.
CASES = counter.CASES
WEIGHTS = json.loads((CASES / "weights.json").read_bytes())
STACK = {key: json.loads((CASES / (key + ".json")).read_bytes())
         for key in ("vacancy", "inner", "order", "frame")}


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def weight_proof(bundle, combined, traces):
    release = counter.validate(combined)
    reference = obs.canonical([obs.read(bundle / f"mixed/Count/trace{i}.json") for i in range(8)])

    def project(records):
        return json.loads(counter.observe(
            "project", combined/"arith.ofuda", combined/"inventory.json", combined/"definitions.txt",
            obs.canonical(records), combined/"arith.evidence", CASES/"WeightRow.lean.in", reference))

    checked = project(traces)
    refused = weight_controls(traces, project)
    digest = sha256(obs.canonical(traces)).hexdigest()
    check(digest == WEIGHTS["trace"], "different observer output")
    rows = [stats for stats, _ in checked]
    generated = {f"LoanWeightsRow{i+17}": code for i, (_, code) in enumerate(checked)}
    new = {name: generated[name] if name in generated else (machine.HERE / f"{name}.lean").read_text()
           for name in WEIGHTS["modules"]}
    plan = CASES / "weights.json"
    audit = counter.observe("weights", plan, CASES / "Audit.lean.in")
    walk = counter.observe("walk", plan, CASES / "Weights.lean.in")
    branches = [b for row in rows for b in row["branches"]]
    summary = dict(goals=len(rows), branches=len(branches), full=sum(b["rows"] for b in branches),
                   projected=sum(b["projected"] for b in branches), dropped=sum(len(b["dropped"]) for b in branches),
                   active=sum(b["selected"] for b in branches))
    report = dict(release=release, traces=digest, harness=obs.HARNESS, rows=rows, summary=summary,
                  refused=refused, kernel_refusals=12, kernel_erasure_control=1)
    return new, (audit + walk).decode(), report


def weight_controls(traces, project):
    bad = []
    for name, edit in [
        ("aggregate weight", lambda t: t["weights"][0].__setitem__(0, 1)),
        ("missing weight", lambda t: t["weights"][0].pop()),
        ("matrix", lambda t: t["branches"][0][1].__setitem__(0, "256")),
        ("column order", lambda t: t["dags"][0]["columns"].reverse()),
        ("premise", lambda t: t["dags"][0]["included"].__setitem__(1, True)),
        ("host cell", lambda t: t["calls"][0]["cells"].__setitem__(0, 1)),
        ("host weight", lambda t: t["calls"][0]["weights"].__setitem__(0, 0)),
        ("binder", lambda t: t["goal"]["binders"].reverse()),
        ("identity", lambda t: t["expected"].__setitem__("goal", "other")),
        ("checker", lambda t: t["kernel"].__setitem__("entry", 0)),
    ]:
        changed = deepcopy(traces)
        edit(changed[0])
        try:
            project(changed)
        except ValueError:
            bad.append(name)
        else:
            raise ValueError("accepted changed " + name)
    return bad


def weight_projection(bundle, combined, traces, prefix):
    import loan_counter_final as claims
    owner = bundle / "ownership"
    new, audit, production = weight_proof(bundle, combined, traces)
    suffix = extension(combined, owner, prefix)[0]
    goals, _ = claims.source(bundle, combined)
    parents = machine.parents(bundle)
    extras = dict(suffix, LoanCounterClaims=goals, LoanCounterGoals=(machine.HERE / "LoanCounterGoals.lean").read_text())
    check(not parents.keys() & extras.keys() and not new.keys() & (parents.keys() | extras.keys()),
          "ambiguous proof module")
    sources = machine.closure({**parents, **extras, **new}, ["LoanWeightsExecution", "LoanWeightsControls"])
    check(new.keys() <= sources.keys(), "orphaned weight proof")
    prior = {k: v for k, v in sources.items() if k not in new}
    inputs = dict(prior=machine.digests(prior), extension=machine.digests(new),
                  production=production, audit=sha256(audit.encode()).hexdigest())
    return prior, new, audit, inputs


def stack_proof(stage):
    plan = STACK[stage]
    template = "Stack.lean.in" if "exercise" in plan else "Order.lean.in"
    audit = counter.observe(stage, CASES / (stage + ".json"), CASES / "Audit.lean.in", CASES / template)
    modules = {n: (machine.HERE / (n + ".lean")).read_text() for n in plan["modules"]}
    return modules, audit.decode()


def stack_projection(stage, bundle, combined, traces, prefix):
    import loan_counter_final as claims
    common = machine.parents(bundle)
    old = machine.closure(common, ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    joint, _, _, release = machine.extension(old, combined)
    rebased = extension(combined, bundle / "ownership", prefix)[0]
    scalar, _, report = weight_proof(bundle, combined, traces)
    goals = dict(LoanCounterClaims=claims.source(bundle, combined)[0],
                 LoanCounterGoals=(machine.HERE / "LoanCounterGoals.lean").read_text())
    for group in (joint, rebased, scalar, goals):
        check(not common.keys() & group.keys(), "ambiguous module")
        common.update(group)
    for key in ("vacancy", "inner"):
        plan = STACK[key]
        new, audit = stack_proof(key)
        name = plan["exercise"]
        exercise = (machine.HERE / (name + ".lean")).read_text()
        check(not common.keys() & new.keys() and name not in common and name not in new, "ambiguous module")
        sources = machine.closure(common | new | {name: exercise}, (name, plan["controls"]))
        check(new.keys() <= sources.keys(), "orphaned proof module")
        common = {n: text for n, text in sources.items() if n != name}
        if stage == key:
            prior = {n: text for n, text in common.items() if n not in new}
            inputs = dict(prior=machine.digests(prior), extension=machine.digests(new),
                          extra=machine.digests(dict(audit=audit, exercise=exercise)),
                          release=release, scalar=report["summary"], controls=plan["count"])
            return prior, new, audit, exercise, inputs
    raise ValueError("unknown stack proof")


def check_stage(stage, inputs, raw, *, archive):
    counter.observe("archive" if archive else "record", CASES / (stage + ".json"),
                    machine.scalar.canonical(inputs), raw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("rebase", "weights", "vacancy", "inner"), default="rebase")
    parser.add_argument("--bundle", required=True, type=Path,
                        help="prior S1 packet containing mixed/ and ownership/, or ownership/ alone for rebase")
    parser.add_argument("--combined", required=True, type=Path)
    parser.add_argument("--observed", required=True, type=Path,
                        help="16 prefix traces for rebase, eight suffix traces for later stages")
    parser.add_argument("--rebase-observed", type=Path, help="the original 16 traces for the later stages")
    parser.add_argument("--harness", type=Path, help="observe production once per receipt")
    parser.add_argument("--checked-dependencies", type=Path, action="append",
                        help="reuse previously checked parent objects after matching the sources")
    parser.add_argument("--emit", type=Path, help="also write matching sources into a new directory")
    parser.add_argument("--objects", type=Path, help="also retain the checked weight modules")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    result = parser.add_mutually_exclusive_group(required=True)
    result.add_argument("--report", type=Path, help="fresh report path for a Lean replay")
    result.add_argument("--check-report", type=Path, help="verify a pinned report without executing Lean")
    args = parser.parse_args()
    path, bundle, stage = args.combined.resolve(), args.bundle.resolve(), args.stage
    prefix = stage == "rebase"
    if bool(args.rebase_observed) == prefix:
        parser.error("--rebase-observed is required only after the rebase stage")
    if args.objects and stage != "weights" or args.harness and stage not in ("rebase", "weights"):
        parser.error("only weights may keep objects, and only rebase and weights take a harness")
    check(not (args.check_report and (args.harness or args.checked_dependencies or args.objects)),
          "an offline check cannot use a harness or external objects")
    check(not args.report or not args.report.exists(), "choose a fresh report")
    check(not args.harness or not args.observed.exists(), "choose a fresh trace archive")
    check(not args.objects or not args.objects.exists(), "choose a fresh object directory")
    if args.harness:
        counter.validate(path)
        traces = observe(path, args.harness.resolve(), suffix=not prefix)
    else:
        traces = read(args.observed)
    if prefix:
        owner = bundle / "ownership" if (bundle / "ownership").is_dir() else bundle
        prior, new, audit, inputs = projection(path, owner, traces)
        extra = {"LoanRebaseAudit": audit}
        print(f"Matched {len(prior)} parent sources, {len(new)} proof modules, 24 statement and witness "
              "identities, 16 rebased observations and 9 controls.", flush=True)
    elif stage == "weights":
        prior, new, audit, inputs = weight_projection(bundle, path, traces, read(args.rebase_observed))
        print(len(prior), "parent modules,", len(new), "weight modules.", inputs["production"]["summary"], flush=True)
        extra = {"LoanWeightsAudit": audit}
    else:
        prior, new, audit, exercise, inputs = stack_projection(stage, bundle, path, traces, read(args.rebase_observed))
        name = STACK[stage]["exercise"]
        extra = {name: exercise, name.removesuffix("Exercise") + "Audit": audit}
        label = "physical stack" if stage == "vacancy" else "inner call"
        print(len(prior), "parent modules and", len(new), label, "proof modules.", flush=True)
    if args.harness:
        with args.observed.open("xb") as output:
            output.write(gzip.compress(obs.canonical(traces), mtime=0))
    if args.emit:
        args.emit.mkdir()
        for key, code in (prior | new | extra).items():
            dest = args.emit / loans.proof.file(key)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
    if args.check_report:
        raw = args.check_report.read_bytes()
        if prefix or stage == "weights":
            check(sha256(raw).hexdigest() == (PIN if prefix else WEIGHTS["pin"]), "changed report")
            report = json.loads(raw)
            check(summary(inputs, report["replay"], report["assumptions"]) == raw,
                  "changed proof, release, traces or replay")
        else:
            check_stage(stage, inputs, raw, archive=True)
        if prefix:
            print("Reproduced the recorded observations and proof sources without Lean.")
        else:
            print("Matched proof, release, observations and report. No Lean execution in this mode.")
        return
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-rebase-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(tree, args.checked_dependencies, prior)
            print("Reusing previously checked parent objects." if prefix else "Using previously checked parent objects.",
                  flush=True)
        else:
            machine.replay(tree, prior, args.jobs)
        replay = machine.replay(tree, new, args.jobs)
        assumptions = machine.execute(tree, ["--stdin"], audit)
        if prefix or stage == "weights":
            raw = summary(inputs, replay, assumptions)
        else:
            (tree / (name + ".lean")).write_text(exercise)
            vm = machine.execute(tree, ["--run", name + ".lean"])
            raw = scalar.canonical(dict(inputs=inputs, replay=replay, assumptions=assumptions, vm=vm))
            check_stage(stage, inputs, raw, archive=False)
        if args.objects:
            args.objects.mkdir()
            for module in new:
                for ext in ("lean", "olean"):
                    shutil.copyfile(tree / f"{module}.{ext}", args.objects / f"{module}.{ext}")
    with args.report.open("xb") as output:
        output.write(raw)
    if prefix or stage == "weights":
        print(assumptions[0], "Replay report", sha256(raw).hexdigest())
    else:
        print(*vm, *assumptions, sep="\n")
        print("Replay report", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
