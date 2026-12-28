"""Regenerate every saved-canary proof and its linked normal-branch theorem."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import struct
import time
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from core_closed import abi_layout, closed_theorem, execute
from core_expr import Terms, boolean
from core_stack import StackPointer, stack_read
from release.composition import FixtureDomains
from flow import PIN, annotate, linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release import (
    guard_indirect, guard_indirect_digest, guard_indirect_final, guard_indirect_init,
    guards,
    guard_indirect_sha, guard_indirect_sha_fixtures, guard_indirect_text,
)

GROUPS = {
    "frame": ("Frame", "frame-guards.json", "FrameGuardEffects.lean", "proposal_sha256", 5),
    "init": ("Initial", "initial-guards.json", "InitialGuard.lean", "proposal_sha256", 2),
    "final": ("Finalizer", "final-guards.json", "FinalGuard.lean", "proposal_sha256", 2),
    "digest": ("Digest", "digest-guards.json", "GuardDigest.lean", "source_sha256", 4),
    "text": ("TextEntry", "text-guards.json", "TextGuard.lean", "source_sha256", 2),
    "update": ("Update", "sha-guard.json", None, None, 2),
    "sha_fixtures": ("ShaFixture", "sha-fixture-guards.json", "ShaFixtureGuards.lean", "lean_sha256", 6),
    "units": ("UnitFixture", "unit-guards.json", "UnitGuardWrites.lean", "lean_sha256", 8),
}


class ChangedSlot(Exception):
    """Stop the independent evaluator at the altered indirect return."""


class UnitObserver(FixtureDomains):
    """Capture fetch ancestry and ABI arguments from the forked evaluator."""
    def __init__(self, core, image, t, names, start, raw, stop=None):
        super().__init__(core, image, t, names, start, raw)
        self.steps, self.visits, self.loans = [], {}, {}
        self.stop = stop

    def step(self, word, regs, get, put):
        rn = word >> 5 & 31
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        # Forks copy regs. Each child refers to the exact preceding fetch.
        self.steps.append([regs.get("guardStep", 0), word, len(regs.get(-3, ())),
                           base.offset if isinstance(base, StackPointer) else None])
        regs["guardStep"] = len(self.steps)
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        pc = self.site(dest)
        cache = dest == self.cache_entry
        callee = dest
        if cache:
            callee, = [a for a, (name, _) in self.entries.items() if name == "literal::format"]
        name, fn = self.entries[callee]
        self.visits.setdefault((pc, dest), []).append([regs["guardStep"], len(regs[-3])])
        loans = self.loans.setdefault((pc, dest), set())

        def add(pointer, size, label):
            require(isinstance(pointer, StackPointer), "mutable loan lacks a private stack base")
            if (pc, label) == self.stop:
                raise ChangedSlot(pointer.offset, size)
            loans.add((label, pointer.offset, size))

        reg = 0
        for param in fn["params"]:
            mode, index = param["mode"], param["local"]
            if mode == "Ghost":
                continue
            ty = fn["locals"][index]["ty"]
            if isinstance(ty, dict) and "Slice" in ty:
                if mode == "RefMut":
                    desc = regs[reg].offset
                    size = stack_read(self.t, regs, desc+8, 64).literal
                    require(isinstance(size, int), "unbounded mutable slice")
                    add(stack_read(self.t, regs, desc, 64), size, f"X{reg} mutable slice")
                else:
                    require(mode == "Ref", "unexpected slice ABI")
                reg += 1
            else:
                layout = abi_layout(self.core, ty)
                if mode == "RefMut" or mode == "Value" and layout.size > 16:
                    add(regs[reg], layout.size, f"X{reg} writable object")
                reg += 1 if mode != "Value" or layout.size > 16 else (layout.size+7)//8
        result = abi_layout(self.core, fn["ret"])
        if result.size > 16:
            add(regs[8], result.size, "X8 indirect result")
        if cache:
            for r in (3, 4):
                add(regs[r], 2, f"X{r} literal cache")
        return super().invoke(dest, regs, get)


def unit_steps(image, core, names, base, raw, stop=None):
    t = Terms()
    t.concrete_stack = True
    observer = UnitObserver(core, image, t, names, base, raw, stop)
    paths, excluded = execute(raw, {}, t, boolean(True), 1, True, base, image, calls=observer)
    require(paths and not excluded, f"incomplete fixture execution: {excluded}")
    total, _ = t.outcomes(paths, 1)
    return observer, closed_theorem(t, f"complete{base}", total)


def unit_control(image, core, names, raw, site, observer):
    # Repeat the existing hidden-return control on the same symbolic machine.
    label = "X8 indirect result"
    pc, dest = next(key for key, loans in sorted(observer.loans.items())
                    if any(kind == label for kind, _, _ in loans))
    start, ws = site["start"], words(raw)
    index = (pc-start)//4
    setup = next(i for i in range(index-1, -1, -1) if ws[i] & 0xffc003ff == 0xd10003a8)
    modified = (ws[setup] & ~(4095 << 10)) | (-site["fp_offset"] << 10)
    data = bytearray(raw)
    struct.pack_into("<I", data, 4*setup, modified)
    try:
        unit_steps(image, core, names, start, bytes(data), (pc, label))
    except ChangedSlot as changed:
        offset, size = changed.args
        return [setup, modified, pc, dest, offset, size]
    raise ValueError("missing hidden-return control")


def unit_observations(image, core):
    imports, probes = linkage(image)
    terminal, = [a for a, name in imports.items() if name == "___stack_chk_fail"]
    got, = [a for a, symbol in image.bind_names.items() if symbol == ("___stack_chk_guard", 1, 0)]
    names = {"::".join(fn["name"][k] for k in ("module", "name")) for fn in core["fns"]}
    rows, body = [], bytearray()
    for fid, (base, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]
        if fn["name"]["module"] not in {"literal", "payload", "simdutf8"} or not fn["test"]:
            continue
        ws = words(raw)
        depths, _ = annotate(base, ws, set(image.starts), imports, probes)
        guard = guards.guard_site(image, base, ws, depths, terminal, got)
        if not guard:
            continue
        require(fn["ret"] == "Unit" and not any(fn[k] for k in ("params", "requires", "effects")),
                "guarded Unit fixture must have a closed domain")
        name = "::".join(fn["name"][k] for k in ("module", "name"))
        trace, whole = unit_steps(image, core, names, base, raw)
        calls = [[pc, dest, trace.entries[dest][0] if dest != trace.cache_entry else trace.cache_symbol,
                  trace.visits[pc, dest], sorted(loans)] for (pc, dest), loans in sorted(trace.loans.items())]
        control = None
        if name == "literal::literal_spelling_and_invalid_text":
            control = unit_control(image, core, names, raw, guard, trace)
        body.extend(raw)
        rows.append([name, fid, base, len(body), max(depths), guard["frameDepth"],
                     guard["frameDepth"]-guard["fp_offset"], guard["save"], guard["branch"],
                     guard["failure"], trace.steps, calls, whole, control])
    return rows, body


def unit_guards(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    rows, body = unit_observations(image, core)
    templates = [HERE/"guard_indirect.lean.inc", HERE/"guard_indirect_unit.lean.inc"]
    report, source = json.loads(run_checker("release/guard_units", [], [encoded(rows), body], trailing=templates))
    path = out/"UnitGuardWrites.lean"
    path.write_text(source)
    guards.compile_module(path, out)
    report.update(image_sha256=sha(image.data), lean_sha256=sha(path.read_bytes()))
    write_json(out/"unit-guards.json", report)
    return report


def body(source):
    return "\n".join(line for line in source.splitlines() if not line.startswith("import "))


def decode_image(im,core):
    names={a:("::".join(core["fns"][fid]["name"][k] for k in ("module","name")),fid)
           for fid,(a,_) in im.core_entries(core).items()}
    imports,probes=linkage(im)
    terminal,=[pc for pc,s in imports.items() if s=="___stack_chk_fail"]
    got,=[pc for pc,s in im.bind_names.items() if s==("___stack_chk_guard",1,0)]
    functions={}
    protected={}
    all_starts=set(im.starts)
    for start in im.starts:
        ws=words(im._function_bytes(start))
        functions[start]=ws
        depths,_=annotate(start,ws,all_starts,imports,probes)
        site=guards.guard_site(im,start,ws,depths,terminal,got)
        if site:
            name,fid=names[start]
            require(name not in protected, "duplicate protected Core name")
            protected[name]=(fid,site,max(depths))
    expected = guards.expected_guarded_entries({name for name, _ in names.values()})
    require(protected.keys() == expected and sum(map(len,functions.values()))*4 == im.text.size,
            "expected all guarded routines and all of linked __text")
    return protected,functions,terminal,got


def one_update(folder,report,row,site,ws,loans):
    start=site["start"]
    stem=f"ShaLoansAt{start}"
    proposal=(folder/(stem+".lean")).read_text()
    require(sha(proposal.encode())==loans["lean_sha256"][stem+".lean"] and
            "def code : Array Nat := "+literal(ws) in proposal, "SHA caller words differ from this release")
    calls=[s for s in report["sites"] if s["caller"]==row["routine"]]
    require(len(calls)==1,"expected one compressor call per SHA update")
    call=calls[0]
    require(call["guard_offset_from_entry_sp"]==site["fp_offset"]-site["frameDepth"],"update guard offset mismatch")
    lookup=[f"guarded{call['pc']}","indexedGuard","indirectStoreInventory",
            *(f"contextGuard{c['pc']}" for c in row["context_stores"])]
    text=(folder/f"GuardShaAt{start}.lean").read_text()
    # The input report has no generated module hash for this proof. Reconstruct precisely
    # the evidence from the linked routine and match the emitted module byte for byte.
    expected=[f"import {stem}", "import GuardShaModel", "open Norito.Native.ShaLoans Norito.Release.GuardSha",
              "set_option maxRecDepth 524288","set_option maxHeartbeats 0",guard_indirect_sha.call_proof(call,site)]
    code,recovered=guard_indirect_sha.update_proofs(start,ws,site,call)
    require(recovered==row,"unexpected indexed store or context footprint")
    expected.extend(code)
    if row["routine"]=="sha2::update": expected.append(guard_indirect_sha.overlap_control(call,site)[0])
    require("\n".join(expected)+"\n"==text,"SHA update proof source does not match decoded words")
    return body(proposal)+"\n"+body(text),lookup


def inventory(protected, functions, terminal, cookie):
    rows = []
    for name, (fid, site, depth) in protected.items():
        code = functions[site["start"]]
        decoded = guards.semantic_proofs(site, code, fid, cookie, terminal)
        declarations = [line for line in decoded
                        if line.startswith("def ") or line.startswith("theorem ") and "Decoded :" in line]
        rows.append(dict(name=name, fid=fid, site=site, depth=depth, decoded="\n".join(declarations)))
    order = sorted(range(len(rows)), key=lambda i: rows[i]["name"])
    data = dict(rows=rows, terminal=terminal, order=order, functions=[[pc, len(ws)] for pc, ws in functions.items()])
    raw = b"".join(struct.pack(f"<{len(ws)}I", *ws) for ws in functions.values())
    return json.loads(run_checker("release/guard_inventory", ["scan"], [encoded(data), raw]))


def body_proofs(image, core, out, groups):
    t0 = time.monotonic()
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    require(set(groups) == set(GROUPS), "missing or unexpected guard proof group")
    folders = {k: Path(p).resolve() for k, p in groups.items()}
    image_digest, core_digest = sha(image.data), sha(encoded(core))
    bound, functions, terminal, cookie = decode_image(image, core)
    stock = inventory(bound, functions, terminal, cookie)
    source = ["import Lean", "import Std.Tactic", "import GuardShaModel", "import TextObjectCandidate",
              "import TextFixtureDomains", (HERE / "guard_indirect_package.lean.inc").read_text(),
              "set_option maxRecDepth 524288", "set_option maxHeartbeats 0", stock["inventory"]]
    receipts, observed = {}, []
    for key, (ns, report_name, filename, hashkey, count) in GROUPS.items():
        folder = folders[key]
        raw = (folder / report_name).read_bytes()
        rpt = json.loads(raw)
        require(rpt["image_sha256"] == image_digest, f"wrong release image for {key}")
        receipts[key] = sha(raw)
        if key == "update":
            loans = json.loads((folder / "composition.json").read_bytes())
            require(loans["image_sha256"] == image_digest and loans["sorted_core_json_sha256"] == core_digest,
                    "incorrect SHA incoming-loan identity")
            records = []
            for row in rpt["updates"]:
                name = row["routine"]
                require(name in bound, "unbound update")
                site = bound[name][1]
                start = site["start"]
                code, labels = one_update(folder, rpt, row, site, functions[start], loans)
                source.extend([f"namespace Group{ns}{start}", code, f"end Group{ns}{start}"])
                records.append(dict(routine=name, declarations="\n".join(labels)))
        else:
            data = (folder / filename).read_bytes()
            require(sha(data) == rpt[hashkey], f"changed {key} source after its image-bound proof")
            source.extend([f"namespace Group{ns}", body(data.decode()), f"end Group{ns}"])
            records = rpt["entries"]
        observed.append([key, ns, count, records])
    rows = [dict(name=name, fid=fid, depth=depth, site=site) for name, (fid, site, depth) in bound.items()]
    claims = json.loads(run_checker("release/guard_inventory", ["claims"],
                                    [encoded(dict(rows=rows, groups=observed))]))
    source.extend(["namespace Norito.Release.PackageGuard", "open Norito.Release.GuardPackage",
                   stock["theorem"], claims["theorems"], "end Norito.Release.PackageGuard",
                   "run_cmd do", "  for ax in ← Lean.collectAxioms `Norito.Release.PackageGuard.allGuardedBodies do",
                   '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"'])
    deps = [out, folders["update"], folders["text"] / "domains", folders["text"] / "object",
            PIN / ".lake/build/lib/lean"]
    digest = compile_guard(out, "PackageGuardBodies", "\n".join(source) + "\n", deps)
    report = dict(image_sha256=image_digest, sorted_core_json_sha256=core_digest,
                  theorem="Norito.Release.PackageGuard.allGuardedBodies", source_sha256=digest,
                  body_claims=claims["body_claims"], inventory_claims=stock["inventory_claims"],
                  linked_words=stock["linked_words"], group_reports_sha256=receipts, entries=claims["entries"],
                  elapsed_seconds=round(time.monotonic() - t0, 2),
                  meaning="Conjunction of the original body/footprint statements, preserving each theorem's stack, loan, ABI and instruction-model hypotheses.")
    write_json(out / "package-guards.json", report)
    return report


NORMAL_ORDER = ("frame", "units", "sha_fixtures", "init", "final", "digest", "text", "update")
NORMAL_REPORTS = {key: GROUPS[key][1] for key in NORMAL_ORDER}


def compile_guard(out, module, source, search, *, check=True):
    path = out / (module + ".lean")
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", out,
                    "-o", path.with_suffix(".olean"), path], cwd=PIN, env=env, check=True)
    if check:
        subprocess.run(["leanchecker", module], cwd=PIN, env=env, check=True)
    return sha(path.read_bytes())


def observations(image, core):
    protected, functions, terminal, cookie = decode_image(image, core)
    rows = [dict(name=name, fid=fid, depth=depth, site=site)
            for name, (fid, site, depth) in protected.items()]
    return dict(image_sha256=sha(image.data), cookie=cookie, rows=rows), functions, terminal


def reload_proofs(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    data, functions, terminal = observations(image, core)
    names = {"::".join(fn["name"][k] for k in ("module", "name")) for fn in core["fns"]}
    data["expected"] = sorted(guards.expected_guarded_entries(names))
    base = (HERE / "guard_indirect_reload.lean.inc").read_bytes()
    generated = json.loads(run_checker("release/guard_goals", ["reload"], [encoded(data), base]))
    # The image observer supplies the independent instruction semantics.
    lines = ["import GuardModel", "open Norito.Release.Guards Norito.Native.Flow"]
    for i, row in enumerate(data["rows"]):
        site = row["site"]
        lines.extend(guards.semantic_proofs(site, functions[site["start"]], i, data["cookie"], terminal))
    for name, source in (
        ("Flow", (HERE.parent / "Flow.lean").read_text()),
        ("GuardModel", "import Flow\n" + (HERE / "guards.lean.inc").read_text()),
        ("ShaLoans", "import Flow\n" + (HERE / "compose_sha.lean.inc").read_text()),
        ("GuardShaModel", "import ShaLoans\nimport GuardModel\n" + (HERE / "guard_indirect_sha.lean.inc").read_text()),
    ):
        compile_guard(out, name, source, [out], check=False)
    compile_guard(out, "GuardSequences", "\n".join(lines) + "\n", [out])
    digest = compile_guard(out, "GuardReload", generated["source"], [out])
    report = generated["report"]
    require(digest == report["source_sha256"], "changed guard reload proof")
    write_json(out / "reload.json", report)
    return report


def normal_proofs(image, core, out, groups, reload):
    out, reload = Path(out).resolve(), Path(reload).resolve()
    out.mkdir(parents=True, exist_ok=True)
    groups = {k: Path(v).resolve() for k, v in groups.items()}
    data, functions, _ = observations(image, core)
    data["reload"] = json.loads((reload / "reload.json").read_bytes())
    data["groups"] = [[k, json.loads((groups[k] / file).read_bytes())] for k, file in NORMAL_REPORTS.items()]
    for row in data["rows"]:
        row["words"] = functions[row["site"]["start"]]
    generated = json.loads(run_checker("release/guard_goals", ["normal"], [encoded(data)]))
    report = generated["report"]
    for (key, source), row in zip(generated["jobs"], report["entries"], strict=True):
        group = groups[key]
        search = [out, group, group / "domains", group / "object", reload,
                  groups["final"], PIN / ".lake/build/lib/lean"]
        digest = compile_guard(out, row["model"], source, search)
        require(digest == row["sha256"], "changed normal guard source")
    write_json(out / "normal-guards.json", report)
    return report


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    families = {
        "frame": guard_indirect.frame_fixtures, "init": guard_indirect_init.run,
        "final": guard_indirect_final.run, "digest": guard_indirect_digest.run,
        "text": guard_indirect_text.run, "update": guard_indirect_sha.run,
        "sha_fixtures": guard_indirect_sha_fixtures.run, "units": unit_guards,
    }
    require(families.keys() == GROUPS.keys(), "missing guard proof family")
    with tempfile.TemporaryDirectory(dir=out, prefix=".checking-") as temp:
        stage = Path(temp)/"proofs"
        stage.mkdir()
        groups = {name: stage/name for name in families}
        with ThreadPoolExecutor(max_workers=3) as pool:
            jobs = [pool.submit(verify, image, core, groups[name]) for name,verify in families.items()]
            reload = pool.submit(reload_proofs, image, core, stage/"reload")
            for job in jobs:
                job.result()
            reload.result()
        bodies = body_proofs(image, core, stage/"bodies", groups)
        branches = normal_proofs(image, core, stage/"normal", groups, stage/"reload")
        require(bodies["image_sha256"] == branches["image_sha256"] == sha(image.data), "mixed guard images")
        index = {(r["name"],r["check"]) for r in bodies["entries"]}
        require(index == {(r["name"],r["check"]) for r in branches["entries"]}, "unmatched guard epilogues")
        archive = Path(tempfile.mkdtemp(dir=out,prefix="proofs-"))
        report = {
            "proof_directory":archive.name, "image_sha256":bodies["image_sha256"],
            "guarded_routines":len(index), "linked_instructions":bodies["linked_words"],
            "body_claims":bodies["body_claims"], "inventory_claims":bodies["inventory_claims"],
            "normal_branch_variants":sum(len(r["theorems"]) for r in branches["entries"]),
            "assumptions":branches["assumptions"],
        }
        write_json(stage/"guards.json",report)
        stage.replace(archive)
        write_json(out/"guards.json",report)
    return report


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--mode", choices=("package", "reload", "normal", "bodies", "units"), default="package")
    parser.add_argument("--proofs", type=Path, help="proof directory containing reload and the eight body groups")
    args=parser.parse_args()
    if bool(args.proofs) != (args.mode in ("normal", "bodies")):
        parser.error("--proofs is required only with --mode normal or bodies")
    inputs = Image(args.image), json.loads(args.core.read_bytes()), args.out
    if args.mode == "units":
        report = unit_guards(*inputs)
        print(f"Checked {len(report['entries'])} closed guard fixtures")
    elif args.mode == "normal":
        groups = {k: args.proofs / k for k in NORMAL_REPORTS}
        print(len(normal_proofs(*inputs, groups, args.proofs / "reload")["entries"]), "complete normal guard checks")
    elif args.mode == "bodies":
        groups = {k: args.proofs / k for k in GROUPS}
        print(len(body_proofs(*inputs, groups)["entries"]), "verified guarded routines")
    elif args.mode == "reload":
        print(len(reload_proofs(*inputs)["entries"]), "epilogues connected")
    else:
        result = run(*inputs)
        print(f"Proved the normal guard exit of all {result['guarded_routines']} guarded routines")
