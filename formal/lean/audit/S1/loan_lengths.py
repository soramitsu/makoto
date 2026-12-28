"""Length selectors, execution summaries and ordered forwarding effects."""
from argparse import ArgumentParser
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import loan_counter
import loan_counter_rebase as rebase

machine, obs, check = rebase.machine, rebase.obs, rebase.check
SAMPLES = {
    "Single": """fn set(values: &mut [u8; 257]) {
    values[256] = 137;
}

fn main() {}
""",
    "Flat": """fn touch(values: &mut [u8; 7]) {
    values[6] = 73;
    values[2] = 5;
    values[4] = 19;
}

fn main() {}
""",
    "Deep": """struct Kernel {
    bytes: [u8; 13],
    flag: u8,
}

struct Column {
    item: Kernel,
}

struct Board {
    first: Column,
    second: Column,
}

fn write(board: &mut Board) {
    board.second.item.bytes[12] = 41;
    board.first.item.bytes[7] = 22;
    board.second.item.bytes[4] = 99;
}

fn main() {}
""",
    "Pair": """struct Deck {
    payload: [u8; 9],
}

fn edit(front: &mut Deck, back: &mut [u8; 3]) {
    back[1] = 90;
    front.payload[8] = 17;
    back[2] = 84;
}

fn main() {}
""",
}


def produce(work, out, compiler, observer):
    tool = loan_counter.freeze(compiler, work/"kamotsu", loan_counter.COMPILER)
    inspect = loan_counter.freeze(observer, work/"observe", loan_counter.OBSERVER)
    env = dict(os.environ, PATH=str(work/"empty"), ELAN_HOME=str(work/"absent"),
               KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    out.mkdir()
    results = []
    for name, text in SAMPLES.items():
        here = work / name
        target = out / name
        here.mkdir()
        target.mkdir()
        (here/"main.mkt").write_text(text)
        (here/"main.spec.mkt").write_bytes(b"")
        subprocess.run([inspect, here, here, "--aggregate"], env=env, check=True)
        pkg = loan_counter.native.release(here, tool, text.encode(), env)
        for file in ["main.mkt", "main.spec.mkt", "core.json", "definitions.txt", "inventory.json", "hosts.json"]:
            shutil.copyfile(here / file, target / file)
        for file in ["Kamotsu.lock", "Kamotsu.toml"]:
            shutil.copyfile(pkg / file, target / file)
        release = pkg / "target/release"
        for file in ["arith", "arith.ofuda"]:
            shutil.copyfile(release / file, target / file)
        shutil.copytree(release/"arith.evidence", target/"arith.evidence")
        if name == "Single":
            results = loan_counter.controls(work, tool, text.encode(), pkg, env,
                [(b"values[256]", b"values[257]", "main::set#s0.bounds.1")])
    return results


NS = "Makoto.S1.Loans.Nested.Borrow.Lengths"
ARR, quote, tree = rebase.emit.ARR, rebase.link.quote, rebase.link.chain.production.tree


def positive(hyps):
    def descend(term, path):
        if term[0] == "and":
            yield from descend(term[1], path + ".1")
            yield from descend(term[2], path + ".2")
        else:
            yield term, path
    for idx, hyp in enumerate(hyps, 1):
        yield from descend(hyp, f"h{idx}")


def anchor(g, alias):
    cmp, k, expr = g["claim"]
    check(cmp in ("lt","le") and k[0] == "int" and expr[:2] == ["app","Makoto.Seq.len"],
          "changed length claim")
    value, = expr[2]
    names = []
    while value[0] == "proj":
        names.insert(0, value[2])
        value = value[1]
    check(value[0] == "var", "unknown root")
    current = root = value[1]
    facts = list(positive(g["hyps"]))
    via, rewrites = [], []
    if alias:
        origins = [(e[2][1], occurrence) for e, occurrence in facts
                   if e[0] == "eq" and e[1] == ["var",root] and e[2][0] == "var"]
        (current, witness), = origins
        rewrites.append(witness)
        via.append(current)
    referent = ["var",current]
    for field in names:
        referent = ["proj",referent,field]
    lengths = [(e[2][1], occurrence) for e, occurrence in facts
               if e[0] == "eq" and e[1] == ["app","Makoto.Seq.len",[referent]] and e[2][0] == "int"]
    (width, occurrence), = lengths
    rewrites.append(occurrence)
    return dict(root=root, via=via, rewrites=rewrites, names=names, width=int(width),
                high=int(k[1]), strict=cmp == "lt")


def common(name, *imports, defs=""):
    return "".join("import " + i + "\n" for i in imports) + defs + f"""
namespace {NS}.{name}
open NativeProof CoreJson EvidenceReplay Windows Sequence.Certificates
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072
"""


def core(path):
    raw = (path / "core.json").read_bytes()
    return f"""
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def json : J := {tree(json.loads(raw))}
def p : Schema.Program := (Schema.decode json).getD ⟨"",[],[],[],[],[],[],[],none⟩
theorem encoded : CoreBytes.encode 128 json = some raw := by decide +kernel
theorem projected : CoreBytes.Projected raw Schema.decode p := ⟨128,json,encoded,by core_refl⟩
def g : Sequence.Graph := (Sequence.graph p).getD ⟨[],[],none⟩
theorem received : Sequence.graph p = some g := by core_refl
"""


def details(path):
    doc = obs.read(path / "arith.ofuda")
    goals = obs.read(path / "inventory.json")["goals"]
    def one(row, g):
        data = (path/"arith.evidence"/obs.identity.file_key(row["evidence"])).read_bytes()
        return g, json.loads(data), data
    return [one(r, g) for r,g in zip(doc["obligations"],goals,strict=True)]


def evidence(i, row, linked=False, negative=False):
    g, cert, data = row
    a = anchor(g, cert["translation"] == "congruence")
    names, root = ARR(map(quote,a["names"])), a["root"]
    hyp = ARR(map(tree,g["hyps"]))
    originals = ARR(map(quote,g["binders"]))
    demand = f'⟨{a["high"]},{str(a["strict"]).lower()}⟩'
    name = quote(g["binders"][root])
    label = quote(g["id"])
    if linked:
        existing = "Sequence.Certificates.Link.Combined"
        base = f"def key{i} := {existing}.identities.g{i}\ndef file{i} := {existing}.files.g{i}\n"
    else:
        check(cert["profile"] == obs.identity.PROFILE_4, "unsupported profile")
        base = f"""def key{i} : Expected :=
  ⟨EvidenceSource.profile4,{obs.mixed.digest(cert['base'])},{label},{obs.mixed.digest(g['digest'])}⟩
def file{i} : Bytes := {ARR(map(str,data))}
"""
    code = base + f"""def raw{i} : Source :=
  ⟨{originals}, {hyp}, {tree(g['claim'])},{root},{ARR(map(str,a['via']))}⟩
def ticket{i} : Ticket := ⟨raw{i},key{i},file{i}⟩
"""
    if negative:
        check(cert["translation"] == "direct", "control no longer direct")
        return code + f"""
def layout{i} : Layout := ⟨{names},{a["width"]}⟩
def limit{i} : Cap := {demand}
def cert{i} : Cert := ⟨key{i},.direct,[],[],[],{cert["weights"]},false⟩
theorem canonical{i} : EvidenceWire.canonical cert{i} = some file{i} :=
  canonicalOfData (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem decoded{i} : EvidenceRead.read file{i} = some cert{i} :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl canonical{i}
theorem denied{i} : ticket{i}.check {label} {name} layout{i} limit{i} = none := by
  exact refuseDirect (t := ticket{i}) decoded{i} rfl
"""
    route = "congruence" if a["via"] else "bounds"
    check(cert["translation"] == route and cert['weights'] == [[1]], "wrong route")
    proof = f"Sequence.Certificates.Link.Combined.accepted{i}"
    if not linked:
        proof = f"receipt{i}"
        code += f"""
def cert{i} : Cert := {{ witness4 with toExpected := key{i} }}
theorem canonical{i} : EvidenceWire.canonical cert{i} = some file{i} :=
  canonicalOfData (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem decoded{i} : EvidenceRead.read file{i} = some cert{i} :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl canonical{i}
theorem receipt{i} : replay (collapsed .bounds 0 true) key{i} file{i} = some () :=
  leafAccepted (c := cert{i}) (leaf := firstUpper) decoded{i} canonical{i} plainProfile
    (runRebind (R := route) (g := firstUpper) (c := witness4) key{i} ran4)
"""
    introductions = " ".join([*g['binders'],*(f'h{n}' for n in range(1,len(g['hyps'])+1))])
    cast = "Int.ofNat_lt.mpr" if a['strict'] else "Int.ofNat_le.mpr"
    op = "<" if a['strict'] else "≤"
    return code + f"""
def layout{i} : Layout := ⟨{names},{a["width"]}⟩
def limit{i} : Cap := {demand}
theorem valid{i} : raw{i}.valid {name} layout{i} limit{i} = true := by decide +kernel
theorem grant{i} : ticket{i}.check {label} {name} layout{i} limit{i} = some () := by
  change replay (collapsed .{route} 0 (decide ({label} = key{i}.id) &&
    raw{i}.valid {name} layout{i} limit{i})) key{i} file{i} = some ()
  rw [valid{i}]
  exact {proof}
theorem original{i} : {g['statement']} := by
  intro {introductions}
  have result : (({a['high']} : Nat) : Int) {op} ({a['width']} : Nat) :=
    {cast} (select grant{i}).fits
  rw [{','.join(a['rewrites'])}]
  exact result
"""


def instance(path):
    name = path.name
    rows = details(path)
    neg = name == "Flat"
    parts = [common(name,"BorrowCertSigned","LoanLengthsControl",defs=(path/"definitions.txt").read_text()),
             core(path)]
    for i, row in enumerate(rows,1):
        parts.append(evidence(i,row,negative=neg and i>1))
    variables = " ".join(f"x{i}" for i in range(1,len(rows)+1))
    arguments = " ".join(f"ticket{i}" for i in range(1,len(rows)+1))
    cases = "".join(f"  | 5,{2*i} => some x{i+1}\n" for i in range(len(rows)))
    checks = "true"
    for i,r in reversed(list(enumerate(rows,1))):
        binder = quote(r[0]["binders"][anchor(r[0],False)["root"]])
        term = f'(x{i}.check {quote(r[0]["id"])} {binder} layout{i} limit{i}).isSome'
        checks = f"((true && {term}) && {checks})"
    goal = "false" if neg else "true"
    cases_rw = "grant1,denied2" if neg else ",".join(f"grant{i}" for i in range(1,len(rows)+1))
    applied = "shape"
    for arg in arguments.split():
        applied = f"congrFun ({applied}) {arg}"
    parts.append(f"""
def table ({variables} : Ticket) : Oracle
{cases}  | _,_ => none

def oracle := table {arguments}

theorem shape : (fun ({variables} : Ticket) => checkItem p g (table {variables}) 5) =
    (fun {variables} => {checks}) := by core_refl

theorem passes : verify p g oracle = {goal} := by
  have item : checkItem p g oracle 5 = {goal} := by
    have eq := {applied}
    unfold oracle
    rw [eq,{cases_rw}]
    rfl
  change ([0,1,2,3,4,5,6].all (checkItem p g oracle)) = {goal}
  simp only [List.all_cons,List.all_nil,item]
  rfl
""")
    if not neg:
        parts.append(f"""
theorem certified : ∀ q, CoreBytes.Projected raw Schema.decode q →
    Sequence.graph q = some g ∧ verify q g oracle = true ∧ ∀ rank, Sequence.Entire (g.env rank) :=
  release projected received passes
""")
    parts.append(f"end {NS}.{name}\n")
    return "".join(parts)


NESTED = {6:[4,5,7], 7:[11,12,13], 8:[14]}


def merged(path):
    rows = details(path)
    selected = [i for ids in NESTED.values() for i in ids]
    parts = [common("Merged","LoanRebaseBound","LoanLengthsResidual"),"""
open Sequence.Demo Sequence.Certificates.Link Calls
"""]
    raw = (path / "core.json").read_bytes()
    parts.append(f"""
def json : J := {tree(json.loads(raw))}
def p : Schema.Program := (Schema.decode json).getD ⟨"",[],[],[],[],[],[],[],none⟩
def carve (q : Schema.Program) : Schema.Program :=
  {{q with fns := q.fns.take 9 ++ q.fns.drop 11, entry := some 9}}
def graph (q : Schema.Program) : Option Sequence.Graph := do
  guard (q.entry == some 11 && q.fns.length == 12)
  Sequence.graph (carve q)

theorem encoded : CoreBytes.encode 128 json = some Combined.packedCore := by decide +kernel
theorem projected : CoreBytes.Projected Combined.packedCore Schema.decode p :=
  ⟨128,json,encoded,by core_refl⟩
theorem received : graph p = some (series 1) := by core_refl
""")
    for i in selected:
        parts.append(evidence(i,rows[i-1],linked=True))
    parts.append(f"""
def batch : Batch := ⟨{','.join(f'ticket{i}' for i in selected)}⟩

def test (b : Batch) (i : Nat) : Bool :=
  (good.lookup i).all fun f => ((carve p).fns[i]?).any fun fn =>
    sites good.types f (oracle b i) (scope fn) (good.code i)
""")
    for proc,ids in NESTED.items():
        # Leave receipts abstract during the Core reduction. The closed
        # receipts have already been proved against their matching bytes.
        terms = []
        for i in ids:
            g = rows[i-1][0]
            label = quote(g["id"])
            name = quote(g["binders"][anchor(g,i in (12,13))["root"]])
            terms.append(f"(b.g{i}.check {label} {name} layout{i} limit{i}).isSome")
        if proc == 6:
            condition = f"(({terms[0]} && ({terms[1]} && ({terms[2]} && true))) && true)"
        elif proc == 7:
            condition = f"(true && ((true && (true && ({terms[0]} && (true && (true && true))))) && ({terms[1]} && ({terms[2]} && (true && (true && true))))))"
        else:
            condition = f"(({terms[0]} && (true && true)) && true)"
        applied = condition.replace("b.g","ticket")
        parts.append(f"""
theorem shape{proc} : (fun b => test b {proc}) =
    (fun b => {condition}) := by core_refl
theorem passes{proc} : test batch {proc} = true := by
  have h : test batch {proc} = {applied} := congrFun shape{proc} batch
  rw [h,{','.join(f'grant{i}' for i in ids)}]
  rfl
""")
    parts.append(f"""
theorem allSites : Calls.Certified (carve p) good (oracle batch) := by
  intro i f lookup
  have ok : test batch i = true := by
    match i with
    | 6 => exact passes6
    | 7 => exact passes7
    | 8 => exact passes8
    | 0 | 1 | 2 | 3 | 4 | 5 | 9 | _+10 => rfl
  rw [test,lookup] at ok
  cases seen : (carve p).fns[i]? with
  | none => rw [seen] at ok; contradiction
  | some fn =>
    rw [seen] at ok
    exact ⟨_,rfl,ok⟩

theorem total : Sequence.Entire good :=
  Calls.entire allSites (remaining batch)

theorem linked : Combined.Bound16 ∧
    ∀ q, CoreBytes.Projected Combined.packedCore Schema.decode q →
      graph q = some (series 1) ∧ Calls.Certified (carve q) good (oracle batch) ∧
      Sequence.Entire good := by
  refine ⟨Combined.bound,?_⟩
  intro q read
  cases projected.unique read
  exact ⟨received,allSites,total⟩

end {NS}.Merged
""")
    return "".join(parts)


ARCHIVES = dict(Single="2128e8a8d3d04d652c795b44796205424fc0fd4400a435255293ed59fc09ce50",
                Flat="39434c8f4b6099830696e2033333cdfb33a6124e059e000fd50633ea94c78389",
                Deep="31cd347b4f568da3ad82577500ccc40552fb11b7d3670edd8ae7b35becead755",
                Pair="02ccf741570851da88d499465d667e474a6e3767703596b4314f7424cd09fa1f")
OBSERVED = "a721fffad43c64959af38102142ba11633ae7edc40f22557aaf5b68c05cf69e9"
HAND = ("Path Source Gate Store Edits Program Calls Residual Control Meaning Aliases "
        "Claims Transport Use Outer All Family Negative").split()
ROOTS = ["LoanLengthsNegative", "LoanLengthsFlat", "LoanLengthsPair"]
TARGETS = ["size","select","identified","executed","performed","accepted","run","total","release",
           "Calls.scannedAll","Calls.blocks","Calls.entire","realize","localRealized","afterReturn",
           "continuation","Merged.remaining","Merged.allSites","Merged.total","Merged.linked",
           "Merged.grounded","Merged.everyReturn","Merged.actual","Controls.malformed","refuseDirect",
           "SourceValues.put","SourceValues.fan","SourceValues.relay","SourceValues.dispatch",
           "Transport.single","Transport.range","Transport.distinct","Transport.outside","Transport.positive",
           "Use.put","Use.fan","Use.relay","Use.dispatch","Use.covers","Use.viaObligations","Use.released",
           "Use.necessary","Use.everyReceipt","Use.complete","Use.past",
           "Negative.empty","Negative.stale","Negative.missing",
           "Flat.denied2","Flat.denied3","Flat.passes", "Single.certified","Deep.certified","Pair.certified"]
PIN = "1ed147ec2b21486259545f19afadf86a7059c6137bb645737893c7233d3084aa"


def capture(out, compiler, observer, harness):
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="length-releases-") as tmp:
        work = Path(tmp).resolve()
        controls = produce(work,out/"samples",compiler,observer)
        local = loan_counter.freeze(harness,work/"observeNative",obs.HARNESS)
        traces = {n: rebase.observe(out/"samples"/n,local) for n in SAMPLES}
    (out/"observed.json.gz").write_bytes(gzip.compress(obs.canonical(traces),mtime=0))
    (out/"controls.json").write_bytes(obs.canonical(controls))


def validate(path, kernel):
    root = path/"samples"
    check(sorted(p.name for p in root.iterdir()) == sorted(SAMPLES), "sample inventory")
    result = {}
    traces = json.loads(gzip.decompress((path/"observed.json.gz").read_bytes()))
    check(sha256(obs.canonical(traces)).hexdigest()==OBSERVED, "changed native observations")
    controls = obs.read(path/"controls.json")
    check(controls == ["main::set#s0.bounds.1","O0804"], "changed production control")
    for n in SAMPLES:
        p = root/n
        check(not p.is_symlink() and (p/"main.mkt").read_text()==SAMPLES[n], "source mismatch")
        info = loan_counter.validate(p,archive=ARCHIVES[n],fixture=p/"main.mkt",
                                     total=1 if n=="Single" else 3)
        doc = obs.read(p/"arith.ofuda")
        definitions = (p/"definitions.txt").read_text()
        selectors = []
        for pos,(row,trace) in enumerate(zip(details(p),traces[n],strict=True),1):
            g,cert,data = row
            check(trace["kernel"]==kernel, "different embedded checker")
            if n=="Flat" and pos>1:
                check(cert["translation"]==trace["selector"]=="direct" and
                      trace["statement"]==trace["goal"]["statement"]==g["statement"] and
                      trace["id"]==cert["id"]==g["id"] and trace["definitions"]==definitions and
                      trace["digest"]==cert["goal"]==g["digest"] and trace["weights"]==cert["weights"] and
                      [x[0] for x in trace["goal"]["binders"]]==g["binders"] and
                      trace["dags"][0]["branches"]==trace["branches"],"direct control trace")
                for m,w,host in zip(trace["branches"],cert["weights"],trace["calls"],strict=True):
                    matrix = [[obs.mixed.dag.integer(x) for x in r] for r in m]
                    check(obs.mixed.core.matrix(matrix,w)[0]==host,"control invocation differs")
            else:
                # Reuse the existing one-row, zero-column bounds shape.
                audited = obs.row(4,g,trace,doc,data,definitions)
                check(audited["matrices"] == [[[-1]]] and cert["weights"]==[[1]],
                      "wrong collapsed matrix")
            selectors.append((g["id"],cert["translation"]))
        result[n] = dict(**info,selectors=selectors)
    return dict(samples=result,compiler=loan_counter.COMPILER,observer=loan_counter.OBSERVER,
                traces=OBSERVED,harness=obs.HARNESS,controls=controls)


def projection(owner, artifacts, packet):
    combined = artifacts/"combined"
    source = artifacts/"rebase"
    traces = json.loads(gzip.decompress((source/"observed.json.gz").read_bytes()))
    prior, other, _, inputs = rebase.projection(combined,owner,traces)
    raw = (source/"report.json").read_bytes()
    check(sha256(raw).hexdigest()==rebase.PIN,"rebase report changed")
    sealed = json.loads(raw)
    check(rebase.summary(inputs,sealed["replay"],sealed["assumptions"])==raw,
          "previous proofs, releases or traces changed")
    prior.update(other)
    production = validate(packet,traces[3]["kernel"])
    modules = ["LoanLengths"+suffix for suffix in HAND]
    new = {name: (machine.HERE/f"{name}.lean").read_text() for name in modules}
    new.update({"LoanLengths"+name:instance(packet/"samples"/name) for name in SAMPLES})
    new["LoanLengthsMerged"] = merged(combined)
    check(not prior.keys() & new.keys(), "shadowed proof")
    sources = {**prior,**new}
    closure = machine.closure(sources,ROOTS)
    check(closure.keys() == sources.keys(), "wrong proof inventory")
    targets = TARGETS + [f"Merged.original{j}" for group in NESTED.values() for j in group]
    audit = rebase.scalar.verified.theorem_audit(sorted(new),[NS+"."+s for s in targets],ROOTS)
    inputs = dict(parent=rebase.PIN,prior=machine.digests(prior),extension=machine.digests(new),
                  production=production,audit=sha256(audit.encode()).hexdigest())
    return prior,new,audit,inputs


CASES = loan_counter.CASES
SEMANTIC = {key: json.loads((CASES / (key + ".json")).read_bytes()) for key in ("summaries", "forward")}


def semantic_audits(stage):
    plan = CASES / (stage + ".json")
    audit = loan_counter.observe(stage, plan, CASES / "Audit.lean.in")
    sweep = loan_counter.observe("walk", plan, CASES / "Semantic.lean.in")
    return audit.decode(), sweep.decode()


def semantic_record(stage, inputs, raw, *, archive):
    plan = rebase.scalar.canonical(SEMANTIC[stage])
    loan_counter.observe("archive" if archive else "record", plan, rebase.scalar.canonical(inputs), raw)
    report = json.loads(raw)
    canonical = rebase.scalar.canonical(dict(inputs=inputs, replay=report["replay"],
                                       assumptions=report["assumptions"], dependencies=report["dependencies"]))
    check(canonical == raw, "changed semantic proof report")


def summary_instance(owner, k):
    prefix = f"Index{k}"
    folder = owner / "certificate/observed" / prefix
    raw = owner / "s1/nested-indices" / prefix
    inventory = raw.with_suffix(".inventory.json")
    manifest = folder / "arith.ofuda"
    # Keep the parent's canonical encoding check. The native selector
    # independently reads the published claims and the seven witnesses.
    obs.read(inventory)
    obs.read(manifest)
    return loan_counter.observe("summary", str(k).encode(), raw.with_suffix(".core.json"),
                                inventory, manifest, folder / "arith.evidence",
                                CASES / "Summary.lean.in", CASES / "Ticket.lean.in").decode()


def summary_projection(owner, artifacts):
    packet = artifacts / "lengths"
    parent, extra, _, observed = projection(owner, artifacts, packet)
    raw = (packet / "report.json").read_bytes()
    check(sha256(raw).hexdigest() == PIN, "wrong parent report")
    prior = json.loads(raw)
    check(rebase.summary(observed, prior["replay"], prior["assumptions"]) == raw,
          "parent assumptions, inputs or sources changed")
    parent.update(extra)
    plan = SEMANTIC["summaries"]
    cases = list(range(6))
    generated = {f"LoanSummaryIndex{k}": summary_instance(owner, k) for k in cases}
    new = {name: generated[name] if name in generated else (machine.HERE / f"{name}.lean").read_text()
           for name in plan["modules"]}
    check(not parent.keys() & new.keys(), "proof shadowing")
    needed = machine.closure(parent | new, [plan["root"]])
    check(new.keys() <= needed.keys(), "missing summary module")
    dependencies = {name: source for name, source in parent.items() if name in needed}
    audit, sweep = semantic_audits("summaries")
    inputs = dict(parent=PIN, prior=machine.digests(dependencies), extension=machine.digests(new),
                  audit=sha256(audit.encode()).hexdigest(), sweep=sha256(sweep.encode()).hexdigest(),
                  controls=plan["controls"], exclusions=plan["exclude"], archives=cases,
                  positions=plan["positions"])
    return dependencies, new, audit, sweep, inputs


def forwarding_instance(path):
    intro = common("ForwardExample", "BorrowCertSigned", "LoanForwardProgram",
                   defs=(path / "definitions.txt").read_text()) + core(path)
    rows = details(path)
    check(len(rows) == 3 and rows[2][1]["translation"] == "congruence", "changed return selector")
    tickets = [evidence(i, row).encode() for i, row in enumerate(rows, 1)]
    return loan_counter.observe("forwarding", intro.encode(), *tickets).decode()


def observed_rows(root):
    raw = gzip.decompress((root / "interpreter.json.gz").read_bytes())
    check(sha256(raw).hexdigest() == RUNS, "different interpreter results")
    return json.loads(loan_counter.observe("effects", raw))


FORWARD_MUTATIONS = [(b"d.left.data[10]", b"d.left.data[11]", "main::left#s0.bounds.1"),
             (b"d.left.data[2]", b"d.left.data[11]", "main::swap#s1.bounds.1")]


def capture_forward(root, compiler, observer, harness):
    root.mkdir()
    path = root/"Forward"
    with tempfile.TemporaryDirectory(prefix="loan-forward-") as tmp:
        rejected = loan_counter.produce(Path(tmp).resolve(),path,compiler,observer,
                                                 fixture="LoanForward.mkt",mutations=FORWARD_MUTATIONS)
    (root/"controls.json").write_bytes(obs.canonical(rejected))
    traces = rebase.observe(path,harness)
    (root/"observed.json.gz").write_bytes(gzip.compress(obs.canonical(traces),mtime=0))
    with tempfile.TemporaryDirectory(prefix="forward-interpreter-") as tmp:
        work = Path(tmp).resolve()
        exe = work/"observe"
        subprocess.run(["sh",DRIVER,work,RUST,exe],check=True,
                       env=dict(os.environ,CARGO_BUILD_JOBS="1"))
        raw = subprocess.check_output([exe,path/"core.json"])
        (root/"interpreter.json.gz").write_bytes(gzip.compress(raw,mtime=0))


FORWARD_ARCHIVE = "89514698fa37bc44ddd500ed92806406441d5e0579b3fa07627e446d8c8c9457"
FORWARD_OBSERVED = "28aa743648b9c81a23b988750cac0de078d88a31e0548704e24fd7de3ee6bf15"

DRIVER = machine.HERE.parent/"NativeProof/interpreter_driver.sh"
RUST = machine.HERE/"loan_forward.rs"
# The sealed packet predates the Makoto probe. Its driver identity is
# historical metadata. Fresh captures bind the full build and link driver.
DRIVER_REVISION = "75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f"
ARCHIVED_DRIVER = "e8521bfa445a9b48fc152001f4e85c8002ed5bf3285dcbc5111ae5d94adc6bec"
# The two launcher versions linked byte-identical loan_forward and
# loan_counter observers with the same Cargo artifacts and output paths.
# Requalify the adapter before using a changed driver with the old report.
REPLAY_DRIVER = "5b2dfbb50d96be0194b65f11720ba1a89ea200e8007e5773631119fdd8579ad9"
RUNS = "875e43b72346dbc4aedefc83a74f19fec744db1cb6db6cba5a8e7ab1f5cabe90"
EVAL = """import Lean
import LoanForwardEvaluate
open Lean Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
#eval IO.println (toJson examples).compress
"""


def driver_digest():
    probes = DRIVER.parent / "probes"
    files = [DRIVER, DRIVER.parent / "probe.sh", probes / "Kamotsu.toml",
             *sorted((probes / "src").rglob("*.mkt"))]
    return sha256(obs.canonical({str(p.relative_to(DRIVER.parent)): obs.sha(p) for p in files})).hexdigest()


def sealed_driver():
    check(driver_digest() == REPLAY_DRIVER, "changed forwarding probe or link command")
    return machine.historical_digest("formal/lean/audit/NativeProof/interpreter_driver.py",
                                     DRIVER_REVISION, ARCHIVED_DRIVER)


def validate_forward(root, kernel, driver=None):
    path = root/"Forward"
    release = loan_counter.validate(path,archive=FORWARD_ARCHIVE,fixture="LoanForward.mkt",total=3)
    traces = json.loads(gzip.decompress((root/"observed.json.gz").read_bytes()))
    check(sha256(obs.canonical(traces)).hexdigest()==FORWARD_OBSERVED,"wrong native observations")
    rejected = obs.read(root/"controls.json")
    check(rejected==[name for _,_,name in FORWARD_MUTATIONS]+["O0804"],"wrong release controls")
    doc = obs.read(path/"arith.ofuda")
    definitions = (path/"definitions.txt").read_text()
    selectors = []
    for (goal,cert,data),tr,pos in zip(details(path),traces,[4,4,12],strict=True):
        check(tr["kernel"]==kernel,"changed embedded checker")
        audited = obs.row(pos,goal,tr,doc,data,definitions)
        check(audited["matrices"]==[[[-1]]] and cert["weights"]==[[1]],"changed signed claim")
        selectors.append([goal["id"],cert["translation"]])
    observations = observed_rows(root)
    runs = dict(trace=RUNS,source=obs.sha(RUST),driver=driver or sealed_driver(),count=len(observations),
                evaluation=sha256(EVAL.encode()).hexdigest(),
                rows=sha256(obs.canonical(observations)).hexdigest())
    return dict(release=release,traces=FORWARD_OBSERVED,selectors=selectors,controls=rejected,interpreter=runs,
                compiler=loan_counter.COMPILER,observer=loan_counter.OBSERVER,
                harness=obs.HARNESS)


def forward_projection(owner, artifacts, packet, *, driver=None):
    prior, extra, _, _, old = summary_projection(owner, artifacts)
    semantic_record("summaries", old, (artifacts / "summaries/report.json").read_bytes(), archive=True)
    prior.update(extra)
    observed = json.loads(gzip.decompress((artifacts / "rebase/observed.json.gz").read_bytes()))
    production = validate_forward(packet, observed[3]["kernel"], driver)
    plan = SEMANTIC["forward"]
    new = {name: forwarding_instance(packet / "Forward") if name == "LoanForwardEvidence"
           else (machine.HERE / f"{name}.lean").read_text() for name in plan["modules"]}
    check(not new.keys() & prior.keys(), "module name collision")
    needed = machine.closure(prior | new, [plan["root"]])
    check(new.keys() <= needed.keys(), "detached module")
    dependencies = {name: source for name, source in prior.items() if name in needed}
    audit, sweep = semantic_audits("forward")
    inputs = dict(parent=SEMANTIC["summaries"]["pin"], prior=machine.digests(dependencies),
                  extension=machine.digests(new), production=production, exclusions=plan["exclude"],
                  controls=plan["controls"], audit=sha256(audit.encode()).hexdigest(),
                  sweep=sha256(sweep.encode()).hexdigest())
    return dependencies, new, audit, sweep, inputs


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for key in SEMANTIC:
        modes.add_argument("--" + key, dest="stage", action="store_const", const=key)
    parser.add_argument("--bundle", type=Path, required=True, help="ownership packet or its enclosing bundle")
    parser.add_argument("--artifacts", type=Path, required=True, help="root with the parent packets")
    parser.add_argument("--packet", type=Path, help="alternate lengths or forwarding input, new with --compiler")
    parser.add_argument("--compiler", type=Path, help="with --observer and --harness, make a new packet")
    parser.add_argument("--observer", type=Path)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--checked-dependencies", type=Path, action="append")
    parser.add_argument("--emit", type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--report", type=Path)
    group.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    owner, artifacts, stage = args.bundle.resolve(), args.artifacts.resolve(), args.stage
    if (owner / "ownership").is_dir():
        owner /= "ownership"
    packet = args.packet.resolve() if args.packet else artifacts / (stage or "lengths")
    tools = [args.compiler, args.observer, args.harness]
    check(all(tools) or not any(tools), "supply all three frozen tools or none")
    check(not (args.check_report and (args.checked_dependencies or any(tools))),
          "offline verification accepts no external tools or compiled objects")
    check(not args.report or not args.report.exists(), "choose a fresh report")
    driver = None
    if stage == "summaries" and (args.packet or any(tools)):
        parser.error("--summaries reads the ownership and lengths archives directly")
    if all(tools):
        if stage == "forward":
            check(args.packet, "supply all tools and a new --packet path together")
            driver = driver_digest()
            capture_forward(packet, *(tool.resolve() for tool in tools))
            check(driver == driver_digest(), "changed interpreter driver during capture")
        else:
            capture(packet, *tools)
    if stage == "summaries":
        prior, new, audit, sweep, inputs = summary_projection(owner, artifacts)
        label = "LoanSummary"
        print(f"Matched {len(prior)} parent sources, {len(new)} summary modules, six index releases "
              "and the combined release.", flush=True)
    elif stage == "forward":
        prior, new, audit, sweep, inputs = forward_projection(owner, artifacts, packet, driver=driver)
        label = "LoanForward"
        print(f"Matched {len(prior)} parent modules and {len(new)} new modules. "
              "Three production receipts and their traces agree.", flush=True)
    else:
        prior, new, audit, inputs = projection(owner, artifacts, packet)
        label = "LoanLengths"
        print(f"Matched {len(prior)} dependencies and {len(new)} new modules, four native releases, "
              "ten new observations and the combined packet.", flush=True)
    if args.emit:
        args.emit.mkdir()
        for name, code in (prior | new).items():
            dest = args.emit / rebase.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
        (args.emit / (label + "Audit.lean")).write_text(audit)
        if stage:
            (args.emit / (label + "Dependencies.lean")).write_text(sweep)
    if args.check_report:
        raw = args.check_report.read_bytes()
        if stage:
            semantic_record(stage, inputs, raw, archive=True)
            name = "summary" if stage == "summaries" else "forwarding"
            print(f"Reconstructed the sealed {name} report without Lean execution.")
        else:
            check(sha256(raw).hexdigest() == PIN, "report pin changed")
            r = json.loads(raw)
            check(rebase.summary(inputs, r["replay"], r["assumptions"]) == raw,
                  "proofs, releases, command observations or replay changed")
            print("Reconstructed the sealed report without Lean execution.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-lengths-") as tmp:
        folder = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(folder, args.checked_dependencies, prior)
            print("Reusing previously checked dependencies." if stage else "Using previously checked dependencies.",
                  flush=True)
        else:
            machine.replay(folder, prior, 1)
        replay = machine.replay(folder, new, 1)
        assumptions = machine.execute(folder, ["--stdin"], audit)
        if stage:
            dependencies = machine.execute(folder, ["--stdin"], sweep)
        if stage == "forward":
            lines = machine.execute(folder, ["--stdin"], EVAL)
            check(len(lines) == 1 and json.loads(lines[0]) == observed_rows(packet),
                  "Lean and interpreter disagree")
            print("All 1280 interpreter results agree with the Lean effect evaluator.")
    if stage:
        raw = rebase.scalar.canonical(dict(inputs=inputs, replay=replay, assumptions=assumptions,
                                           dependencies=dependencies))
        semantic_record(stage, inputs, raw, archive=False)
    else:
        raw = rebase.summary(inputs, replay, assumptions)
    with args.report.open("xb") as f:
        f.write(raw)
    if stage:
        print(assumptions[0], dependencies[0], "Report", sha256(raw).hexdigest())
    else:
        print(assumptions[0], "Replay report", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
