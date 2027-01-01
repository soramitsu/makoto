#!/usr/bin/env python3
"""Prove defined-input equivalence of selected Core functions and linked ARM64 entries."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import shutil
import sys
import subprocess
import tempfile
from pathlib import Path

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_arm import run as machine
from core_expr import Terms, Unsupported
from core_memory import OptionalReturn, RecordObservable, Slice, StructReturn
from core_source import Core, contract_domain, inputs, width
from core_stack import Calls
from macho import Image, checked_worker, signed, words

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal/lean"
SELECTED = {
    "sha2::rotate_right",
    "sha512::rotate_right",
    "simdutf8::equal_byte",
    "simdutf8::utf8_block",
    "frame::extend_crc",
    "frame::write_word",
    "frame::read_word",
    "collections::can_advance",
    "frame::payload_start",
    "literal::digit",
    "payload::fits",
    "payload::scalar_width",
    "payload::unicode_scalar",
    "payload::varint_width",
    "payload::read_signed",
    "payload::write_signed",
    "payload::read_nonzero",
    "payload::read_char",
    "payload::write_word",
    "payload::read_word",
    "payload::put_le",
    "payload::get_le",
    "payload::write_nonzero",
    "payload::write_char",
    "payload::length_size",
    "payload::write_bool",
    "payload::read_bool",
    "payload::prefix_width",
    "payload::array_stride",
    "payload::read_tag",
    "payload::write_tag",
    "encoder::start",
    "encoder::write_word",
    "encoder::write_wide",
    "encoder::write_nonzero",
    "encoder::write_char",
    "encoder::write_tag",
    "encoder::begin_field",
    "payload::begin_field",
    "payload::read_wide",
    "payload::write_wide",
    "text::length",
}


RELEASE_ENCODER = {"encoder::advance", "encoder::write_bool", "encoder::write_signed"}

# These formulas close by ordinary Lean simplification and congruence/arithmetic.
# Requiring this proof mode prevents an unnoticed downgrade to native evaluation.
KERNEL = set(json.loads((ROOT / "formal/native/saniwa/entries.json").read_bytes())["kernel"])
LRAT = "bv_decide (config := { binaryProofs := false, trimProofs := false, timeout := 120 })"


CONTRACT_SCOPED = {"payload::put_le", "payload::get_le"}
CALLERS = {
    "payload::read_signed": ("read_word",),
    "payload::read_char": ("read_word",),
    "payload::read_nonzero": ("read_word",),
    "payload::read_tag": ("read_word", "get_prefix"),
    "payload::write_tag": ("put_prefix",),
    "encoder::write_wide": ("write_wide",),
    "encoder::write_tag": ("put_prefix",),
}


def linked_callees(core, name, data, address, image):
    """Abstract certified calls only when the linked routine actually calls the entry."""
    candidates = CALLERS.get(name, ())
    if not candidates:
        return ()
    targets = {
        address + 4 * (i + signed(word & 0x3FFFFFF, 26))
        for i, word in enumerate(words(data))
        if word & 0xFC000000 == 0x94000000
    }
    linked = set()
    for i, fn in enumerate(core["fns"]):
        callee = fn["name"]
        if callee["module"] == "payload" and callee["name"] in candidates:
            if image.symbol(f"_mk_fn{i}")[0] in targets:
                linked.add(callee["name"])
    return tuple(n for n in candidates if n in linked)


def equivalence(core, fid, data, address, image, record_return=None, *, record_slice_store=None):
    """Construct the typed Core-to-machine equivalence using both symbolic interpreters."""
    fn = core["fns"][fid]
    t = Terms()
    values, regs, dom = inputs(core, fn, t)
    name = fn["name"]["module"] + "::" + fn["name"]["name"]
    callees = linked_callees(core, name, data, address, image)
    calls = Calls(core, image, t, callees) if callees else None
    source = Core(core, t, calls)
    struct = isinstance(fn["ret"], dict) and "Struct" in fn["ret"]
    observe_unit = isinstance(regs.get(-1), Slice) and regs[-1].mutable and (fn["ret"] == "Unit" or struct)
    if isinstance(regs.get(-1), Slice) and regs[-1].mutable and not (observe_unit or "Option" in fn["ret"]):
        raise Unsupported("no observer for this mutable-slice return type")
    # For width-parametric loops the Core contract proves their structural
    # bound, while a raw out-of-contract call can take arbitrarily many steps.
    contract = contract_domain(fn, t, values, dom) if name in CONTRACT_SCOPED else None
    initial = contract if contract is not None else dom
    record = regs.get(-5)
    if record and not (fn["ret"] == "Unit" or struct):
        raise Unsupported("mutable aggregate with non-unit return")
    paths = source.run(fid, values, initial, observe_unit=observe_unit, observe_record=record)
    if not paths:
        raise Unsupported("no Core return")
    opt = OptionalReturn(core, fn["ret"]) if isinstance(fn["ret"], dict) and "Option" in fn["ret"] else None
    if isinstance(fn["ret"], dict) and "Struct" in fn["ret"]:
        opt = StructReturn(core, fn["ret"])
    if record and struct and opt.size > 16:
        raise Unsupported("separate indirect return slot and mutable record")
    if opt:
        opt.start(t, regs)
    if record:
        opt = RecordObservable(opt, record[1])
    sw = opt.width if opt else 8 if observe_unit else width(fn["ret"])
    if (record or struct) and observe_unit:
        sw += 8
    source_ok, source_val = t.outcomes(paths, sw)
    unit = fn["ret"] == "Unit"
    nw = 1 if unit and not (observe_unit or record) else max(8, sw)
    normal, rejected = machine(data, regs, t, initial, nw, unit, address, image, opt, calls, observe_unit, record_return, record_slice_store)
    if calls is not None and (
        calls.source_used != calls.names.keys() or calls.target_used != calls.names.keys()
    ):
        raise Unsupported("corresponding calls to every abstracted callee required")
    if not normal:
        raise Unsupported("no native return: " + ", ".join(rejected))
    mach_ok, mach_val = t.outcomes(normal, nw)
    equal = t.op(t.resize(source_val, nw), "==", mach_val)
    matches = t.either(t.no(source_ok), t.both(mach_ok, equal))
    if contract is None:
        contract = contract_domain(fn, t, values, dom)
    total = t.either(t.no(contract), source_ok)
    result = t.both(total, t.both(t.no(source.unfinished), matches))
    return t, result, rejected


def obligation(core, fid, data, address, image):
    t, result, rejected = equivalence(core, fid, data, address, image)
    fn = core["fns"][fid]
    name = fn["name"]["module"] + "::" + fn["name"]["name"]
    tactic = "first | rfl | (simp +zetaDelta <;> grind)" if name in KERNEL else LRAT
    return t.theorem(f"entry{fid}", result, tactic), rejected


def check_one(core, image, fid, addr, body, dest, cadical, archive=None):
    name = core["fns"][fid]["name"]
    fqn = name["module"] + "::" + name["name"]
    theorem, excluded = obligation(core, fid, body, addr, image)
    module = "CoreNative" + str(fid)
    file = dest / (module + ".lean")
    audit = Path(__file__).with_name("core_axioms.lean.inc").read_text()
    allow_native = "false" if fqn in KERNEL else "true"
    # Optimized tags and signed encoders expand their nested loops into a single theorem.
    callees = linked_callees(core, fqn, body, addr, image)
    inlined_tag = not callees and fqn in {"payload::read_tag", "encoder::write_tag"}
    heartbeats = 2000000 if inlined_tag or fqn == "encoder::write_signed" else 400000
    file.write_text(
        "import Std.Tactic.BVDecide\nimport Lean\n"
        f"set_option maxRecDepth 65536\nset_option maxHeartbeats {heartbeats}\n"
        "set_option linter.unusedVariables false\n"
        + theorem
        + audit
        + f"\nrun_cmd checkCoreAxioms `entry{fid} {allow_native}\n"
    )
    refutation = dest / module
    refutation.mkdir()
    env = dict(
        os.environ,
        LEAN_PATH=str(dest),
        MAKOTO_CORE_LRAT_DIR=str(refutation),
        MAKOTO_CORE_CADICAL=str(cadical),
    )
    env.pop("MAKOTO_CORE_REPLAY_DIR", None)
    if archive is not None:
        env["MAKOTO_CORE_REPLAY_DIR"] = str(archive / module)
        # Never run a SAT search in replay. The checked wrapper returns only
        # a refutation matching Lean's freshly bit-blasted goal.
        env.pop("MAKOTO_CORE_CADICAL", None)
    solver = Path(__file__).with_name("core_lrat.sh").resolve()
    print(f"Checking {fqn} at {addr:#x}", flush=True)
    subprocess.run(
        [
            "lean",
            "-j1",
            f"-Dsat.solver={solver}",
            "-DwarningAsError=true",
            "-R",
            str(dest),
            "-o",
            str(dest / (module + ".olean")),
            str(file),
        ],
        cwd=FORMAL,
        check=True,
        env=env,
    )
    subprocess.run(["leanchecker", module], cwd=FORMAL, check=True, env=env)
    result = {
        "id": fid,
        "name": fqn,
        "address": addr,
        "bytes": len(body),
        "machine_sha256": hashlib.sha256(body).hexdigest(),
        "excluded_paths": excluded,
        "proof": "lean-kernel" if fqn in KERNEL else "lean-and-lrat",
    }
    result["obligation_sha256"] = hashlib.sha256(file.read_bytes()).hexdigest()
    if fqn in CONTRACT_SCOPED:
        result["domain"] = "all ABI-valid inputs satisfying the Core preconditions"
    if callees:
        result["requires_entries"] = ["payload::" + n for n in callees]
    if fqn not in KERNEL:
        from core_binding import replay

        problem, proof = refutation / "problem.cnf", refutation / "refutation.lrat"
        replay(problem, proof)
        result["cnf_sha256"] = hashlib.sha256(problem.read_bytes()).hexdigest()
        result["lrat_sha256"] = hashlib.sha256(proof.read_bytes()).hexdigest()
    return result


def signed_abi(compiler):
    """Check the two compiled probe entries and replay Makoto's register samples."""
    from core_binding import run_checker
    from core_closed import ClosedCalls
    from core_expr import num

    fixture = Path(__file__).resolve().parent / "signed_abi/probe"
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=FORMAL, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="makoto-signed-abi-") as tmp:
        d = Path(tmp)
        shutil.copy2(fixture / "Kamotsu.toml", d)
        shutil.copytree(fixture / "src", d / "src")
        data = subprocess.check_output([compiler, "emit-core", d])
        code = subprocess.check_output([compiler, "emit-c", d])
        header, table = run_checker("signed_abi", [], [data, code]).split(b"\n", 1)
        (d / "library.c").write_bytes(code)
        (d / "probe.c").write_bytes(table)
        linker = fixture.parents[1] / "linked_library"
        subprocess.run(["sh", linker / "link.sh", "probe.c", "probe.dylib", linker / "flags.txt", d],
                       cwd=d, check=True)
        core, image = json.loads(data), Image(d / "probe.dylib")
        records = image.core_entries(core)
        probes = json.loads(header)
        names = {probe["name"] for probe in probes}
        KERNEL.update(names)
        for probe in probes:
            i = probe["id"]
            addr, body = records[i]
            check_one(core, image, i, addr, body, d, Path(prefix) / "bin/cadical")
            for raw, accepted in probe["cases"]:
                terms = Terms()
                regs = {0: num(raw, 64), -3: ()}
                calls = ClosedCalls(core, image, terms, names)
                domain = calls.invoke(addr, regs, lambda r, w: terms.resize(regs[r], w))
                if domain.literal != int(accepted):
                    raise ValueError(f"wrong physical ABI for i{probe['bits']} argument {raw:#x}")
        print("Verified real i8/i16 native callees and closed-call argument domains.")


def rejection_controls():
    """Run verifier processes and file I/O for the Makoto control plans."""
    from core_binding import encoded, replay, run_checker

    parser = argparse.ArgumentParser(description="Exercise linked, Core and proof-level rejections.")
    parser.add_argument("--core", required=True, type=Path)
    parser.add_argument("--object", required=True, type=Path)
    parser.add_argument("--proof-only", action="store_true", help="Run copy-source and replay checks independently.")
    args = parser.parse_args(sys.argv[2:])
    original = args.core.read_bytes()

    def control(mode, *data):
        return run_checker("core_controls", [mode], data)

    def verdict(kind, label, status, log, published=False):
        observation = encoded(dict(kind=kind, label=label, status=status, published=published))
        try:
            outcome = control("verdict", observation, log)
        except ValueError as error:
            raise ValueError(f"{error} for {label}: {log.decode(errors='replace')}") from error
        print(outcome.decode(), end="", flush=True)

    def observe(command, out, kind, label):
        result = subprocess.run([*command, "--output", out], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        verdict(kind, label, result.returncode, result.stdout, (out / "core-results.json").exists())

    def refusal(action, kind, label):
        try:
            action()
        except ValueError as error:
            verdict(kind, label, 1, str(error).encode())
        else:
            verdict(kind, label, 0, b"")

    with tempfile.TemporaryDirectory(prefix="makoto-native-mutations-") as tmp:
        d = Path(tmp)
        verify = [sys.executable, __file__]
        if not args.proof_only:
            image = Image(args.object)
            metadata = image.entry_metadata(json.loads(original))
            patched, source = d / "mutant.dylib", d / "core.json"
            for case, data in image.controls("core", metadata):
                patched.write_bytes(data)
                source.write_bytes(control("strict", original) if case["strict"] else original)
                observe([*verify, "--core", source, "--object", patched, "--only", case["name"]],
                        d / "results", "image", case["label"])

        plan = json.loads(control("plan"))
        changed = control("destination", original)
        refusal(lambda: run_checker("copy_loop", [], [changed]), "copy", plan["copy"])
        verify.extend(["--core", args.core, "--object", args.object, "--only", plan["entry"]])
        archive = d / "archive"
        report = archive / "core-results.json"
        recheck = [*verify, "--replay", report]
        for command, out in ((verify, archive), (recheck, d / "replayed")):
            subprocess.run([*command, "--output", out], stdout=subprocess.DEVNULL, check=True)
        relative, altered = control("archive", report.read_bytes()).split(b"\n", 1)
        retained = archive / relative.decode()
        retained.with_name(retained.name + ".gz").unlink(missing_ok=True)
        retained.write_bytes(b"")
        refusal(lambda: replay(retained.with_name("problem.cnf"), retained),
                "rup-empty", "empty refutation in independent replay")
        for kind, label in plan["replay"]:
            if kind == "identity":
                report.write_bytes(altered)
            observe(recheck, d / "invalid-replay", kind, label)
        problem, proof = d / "problem.cnf", d / "proof.lrat"
        problem.write_bytes(plan["cnf"].encode())
        proof.write_bytes(plan["proof"].encode())
        replay(problem, proof)
        for label, body in plan["invalid"]:
            proof.write_bytes(body.encode())
            refusal(lambda: replay(problem, proof), "rup", label)


# The independent Core interpreter supplies path observations to the
# Makoto slot and progress readers. They own projection and replay.
def scalar_trace(image, core, fid, pc, body, *, stores=False):
    from core_expr import boolean, typename
    from core_binding import encoded, run_checker

    returns, visits, accesses = [], set(), set()

    def returned(guard, counts):
        # The interpreter charges the current PC before executing it,
        # and branch forks copy the counts, including infeasible paths.
        returns.append((sum(counts.values()), guard))
        if stores:
            visits.update(pc + 4*i for i in counts)

    def store(site, guard, index, width, cap):
        accesses.add((site, guard.name, index.name, width, cap.name))

    terms, _, excluded = equivalence(core, fid, body, pc, image, returned,
                                     record_slice_store=store if stores else None)
    fn = core["fns"][fid]
    values, _, abi = inputs(core, fn, terms)
    domain = contract_domain(fn, terms, values, abi)
    data = dict(binders=terms.binders(), vars=list(terms.vars), memory=terms.memory,
                extra=sorted(terms.extra_memories), excluded=excluded)
    if stores:
        coverage = boolean(False)
        for _, guard in returns:
            coverage = terms.either(coverage, guard)
        indirect = json.loads(run_checker("release/slot_stack", ["scalar-stores"], [encoded(pc), body]))
        data.update(fid=fid, start=pc, roots=[domain.name, coverage.name],
                    events=list(accesses), visits=sorted(visits), returns=len(returns),
                    indirect=indirect)
    else:
        data.update(pc=pc, domain=domain.name, returns=[(n, guard.name) for n, guard in returns])
    data["lines"] = [[v.name, typename(v.width), rhs] for v, rhs in terms.lines]
    return data


def observe_scalars(mode, imagefile, corefile, plan, folder):
    from core_binding import encoded

    image = Image(imagefile)
    core = json.loads(Path(corefile).read_bytes())
    stores = mode == "stores"
    if not stores and mode != "progress":
        raise ValueError("unknown scalar observation")
    for name, fid, pc, start, end in json.loads(Path(plan).read_bytes()):
        body = image.data[start:end]
        trace = scalar_trace(image, core, fid, pc, body, stores=stores)
        if not stores:
            trace.update(bound=None, witness=None, callees=list(linked_callees(core, name, body, pc, image)))
        target = Path(folder) / str(int(fid))
        target.write_bytes(encoded(trace))
        replacement = target.with_suffix(".changed")
        if stores and replacement.is_file():
            changed = scalar_trace(image, core, fid, pc, replacement.read_bytes(), stores=True)
            target.with_suffix(".control").write_bytes(encoded(changed))


def symbolic_roots(terms, groups, **data):
    """Pass expressions from the independent interpreter to the native printers."""
    return dict(data, vars=list(terms.vars),
                lines=[(term.name, term.width, expression) for term, expression in terms.lines],
                roots=[[term.name for term in group] for group in groups])


def primitive_terms(image, core, fn, pc, raw):
    terms = Terms()
    _, registers, domain = inputs(core, fn, terms)
    paths, rejected = machine(raw, registers, terms, domain, 64, False, pc, image)
    if not paths or rejected:
        raise ValueError("partial primitive machine model")
    return symbolic_roots(terms, [terms.outcomes(paths, 64)])


def word_terms(image, core, arbitrary, changed=None):
    from core_expr import boolean, num

    fid, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module":"frame", "name":"write_word"})
    pc, code = image.core_entries(core)[fid]
    if changed is not None:
        if len(changed) != len(code):
            raise ValueError("different word observation length")
        code = changed
    terms = Terms()
    cap, value = terms.var("cap", 64), terms.var("val", 64)
    base = terms.var("off", 64) if arbitrary else num(23, 64)
    desc = Slice(cap, True)
    registers = {0:desc, -1:desc, 1:base, 2:value}
    chosen, refused = machine(code, registers, terms, boolean(True), 8, True, pc, image, observe_unit=True)
    if not chosen:
        raise ValueError("no native word return: " + str(refused))
    return symbolic_roots(terms, [terms.outcomes(chosen, 8)], arbitrary=arbitrary)


def observe_initializer(directory):
    """Return the 40-byte machine observations, including padding and instruction coverage."""
    from core_binding import encoded

    class CompleteSlot(StructReturn):
        def slot(self, terms, registers):
            return self.join(terms, list(reversed(registers[-2])))

    work = Path(directory)
    image = Image(work / "inputs/image")
    core = json.loads((work / "inputs/core").read_bytes())
    fid, linked, _ = json.loads((work / "ids").read_bytes())
    entries = image.core_entries(core)
    pc, original = entries[fid]
    if original != (work / "code").read_bytes() or entries[linked][1] != (work / "child").read_bytes():
        raise ValueError("inconsistent projection ranges")
    fn = core["fns"][fid]
    cases = json.loads((work / "cases").read_bytes())
    for index, code in enumerate([original, *(bytes(data) for _, data in cases)]):
        terms = Terms()
        _, registers, domain = inputs(core, fn, terms)
        slot = CompleteSlot(core, fn["ret"])
        slot.start(terms, registers)
        visited = set()
        paths, refused = machine(code, registers, terms, domain, 320, False, pc, image, slot,
                                 record_return=lambda _, counts: visited.update(counts))
        if not paths or refused:
            raise ValueError("partial encoder initializer")
        packet = symbolic_roots(terms, [terms.outcomes(paths, 320)], layout=slot.fields,
                                size=slot.size, visited=sorted(visited), words=len(code)//4)
        (work / f"initializer-{index}").write_bytes(encoded(packet))


def observe_frame(mode, imagefile, program, *args):
    """Only the independent term observations remain here during the interpreter port."""
    image = Image(imagefile)
    core = json.loads(Path(program).read_bytes())
    if mode == "primitive":
        selection, = args
        entries = image.core_entries(core)
        data = [primitive_terms(image, core, core["fns"][fid], *entries[fid])
                for fid, _, _ in json.loads(Path(selection).read_bytes())]
    elif mode in ("header-store", "frame-store"):
        data = word_terms(image, core, mode == "frame-store")
    elif mode == "word":
        changed_file, = args
        data = [word_terms(image, core, False), word_terms(image, core, True),
                word_terms(image, core, True, Path(changed_file).read_bytes())]
    else:
        raise ValueError("unknown frame observation")
    json.dump(data, sys.stdout, separators=(",", ":"))


def observe_pair(mode, core_file, image_file, changed_file, fid):
    """Expose the two independent symbolic executions for the native witness readers."""
    core = json.loads(Path(core_file).read_bytes())
    image, changed = Image(image_file), Image(changed_file)
    pc, original = image.core_entries(core)[fid]
    pair = []
    for body in (original, changed._function_bytes(pc)):
        if mode == "frame":
            pair.append(primitive_terms(image, core, core["fns"][fid], pc, body))
        elif mode == "progress":
            pair.append(scalar_trace(image, core, fid, pc, body))
        elif mode == "scalar":
            terms, claim, _ = equivalence(core, fid, body, pc, image)
            pair.append(dict(binders=terms.binders(), claim=claim.name, vars=list(terms.vars.items()),
                             memory=terms.memory, extra=sorted(terms.extra_memories),
                             lines=[[term.name, expr] for term, expr in terms.lines]))
        else:
            raise ValueError("unknown symbolic observation")
    json.dump(pair, sys.stdout, separators=(",", ":"))


def observe_terms(imagefile, corefile, plan):
    """Lift only the requested Core and ARM pairs through the independent interpreters."""
    image = Image(Path(imagefile))
    core = json.loads(Path(corefile).read_bytes())
    entries = image.core_entries(core)
    rows = []
    for fid in json.loads(Path(plan).read_bytes()):
        pc, body = entries[fid]
        terms, claim, _ = equivalence(core, fid, body, pc, image)
        rows.append(dict(id=fid, args=terms.binders(), claim=terms.proposition(claim),
                         vars=len(terms.vars), variables=list(terms.vars), memory=bool(terms.memory),
                         memories=int(terms.memory) + len(terms.extra_memories)))
    json.dump(rows, sys.stdout, separators=(",", ":"))


def main():
    if sys.argv[1:2] == ["--observe-terms"]:
        return observe_terms(*sys.argv[2:])
    if sys.argv[1:] == ["--effect-catalog"]:
        json.dump(dict(core=sorted(SELECTED), encoder=sorted(RELEASE_ENCODER)), sys.stdout)
        return
    if sys.argv[1:2] == ["--observe-initializer"]:
        return observe_initializer(*sys.argv[2:])
    if sys.argv[1:2] == ["--observe-frame"]:
        return observe_frame(*sys.argv[2:])
    if sys.argv[1:2] == ["--observe-scalars"]:
        return observe_scalars(*sys.argv[2:])
    if sys.argv[1:2] == ["--observe-code"]:
        _, _, mode, core, image, changed, fid = sys.argv
        return observe_pair(mode, core, image, changed, int(fid))
    if sys.argv[1:2] == ["--mutations"]:
        return rejection_controls()
    if sys.argv[1:2] == ["--signed-abi"]:
        parser = argparse.ArgumentParser(prog=f"{sys.argv[0]} --signed-abi",
                                         description="Check the Darwin ABI for small signed Makoto integers.")
        parser.add_argument("--compiler", type=Path, default=ROOT / "target/makoto/bin/makotoc")
        return signed_abi(parser.parse_args(sys.argv[2:]).compiler.resolve())
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", required=True, type=Path)
    p.add_argument("--object", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--replay", type=Path, help="recheck a previous report's LRAT evidence without SAT search")
    p.add_argument("--only", action="append", choices=sorted(SELECTED | RELEASE_ENCODER))
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = args.output.resolve()
    data = args.core.read_bytes()
    core = json.loads(data)
    img = Image(args.object)
    entries = img.core_entries(core)
    wanted = set(args.only or SELECTED)
    dependencies = set()
    for fid, (addr, body) in entries.items():
        fn = core["fns"][fid]["name"]
        name = fn["module"] + "::" + fn["name"]
        if name in wanted:
            dependencies.update(linked_callees(core, name, body, addr, img))
    if "write_wide" in dependencies:
        wanted.add("payload::write_wide")
    if "read_word" in dependencies or "get_prefix" in dependencies:
        wanted.add("payload::read_word")
    archive = None
    retained = {}
    if args.replay:
        old = json.loads(args.replay.read_bytes())
        if (
            old["image_sha256"] != hashlib.sha256(img.data).hexdigest()
            or old["core_sha256"] != hashlib.sha256(data).hexdigest()
        ):
            raise ValueError("replay artifact identity mismatch")
        retained = {entry["name"]: entry for entry in old["entries"]}
        if len(retained) != len(old["entries"]) or not wanted <= retained.keys():
            raise ValueError("missing or duplicate replay entries")
        directory = Path(old["proof_directory"])
        if not directory.name.startswith("proofs-") or str(directory) != directory.name:
            raise ValueError("invalid proof directory")
        archive = (args.replay.resolve().parent / directory).resolve()
    results = []
    seen = set()
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL, text=True).strip()
    cadical = Path(prefix) / "bin/cadical"
    # Publish only completed evidence. Independent simultaneous runs have separate directories.
    with tempfile.TemporaryDirectory(dir=out, prefix=".staging-") as scratch:
        dest = Path(scratch) / "proofs"
        dest.mkdir()
        # These independently lifted external lemmas share this exact image and Core.
        if "put_prefix" in dependencies:
            external = checked_worker("write_prefixes", img, core, dest / "write-prefix-dependency")
            if "payload::put_prefix" not in external:
                raise ValueError("missing put_prefix proof")
        if "get_prefix" in dependencies:
            external = checked_worker("read_prefixes", img, core, dest / "read-prefix-dependency")
            if "payload::get_prefix" not in external:
                raise ValueError("missing get_prefix proof")
        selected = []
        for fid, (addr, body) in entries.items():
            n = core["fns"][fid]["name"]
            name = n["module"] + "::" + n["name"]
            if name in wanted:
                if name in seen:
                    raise ValueError(f"duplicate Core function {name}")
                seen.add(name)
                selected.append((name, fid, addr, body))

        def verify_entry(arguments):
            name, fid, addr, body = arguments
            row = check_one(core, img, fid, addr, body, dest, cadical, archive)
            if archive and retained[name] != row:
                raise ValueError(f"regenerated evidence metadata mismatch for {name}")
            return row

        # Dependencies above have their own proofs. Per-entry modules can be
        # checked concurrently, and map retains the Core order in the manifest.
        with ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(verify_entry, selected))
        if wanted != seen:
            raise ValueError("missing functions: " + str(wanted - seen))
        # The report commits to both the exact artifacts and the retained proof directory.
        final = out / ("proofs-" + Path(scratch).name.removeprefix(".staging-"))
        report = {
            "image_sha256": hashlib.sha256(img.data).hexdigest(),
            "core_sha256": hashlib.sha256(data).hexdigest(),
            "domain": "all ABI-valid inputs satisfying the Core preconditions, plus every other normal Core return unless an entry specifies its domain",
            "proof_directory": final.name,
            "entries": results,
        }
        manifest = Path(scratch) / "core-results.json"
        manifest.write_text(json.dumps(report, indent=2) + "\n")
        # The rows above commit to the raw proof bytes that replay restores.
        from core_binding import pack_proofs

        pack_proofs(dest)
        dest.rename(final)
        manifest.replace(out / "core-results.json")
    print(f"Accepted {len(results)} complete ABI entries", flush=True)


if __name__ == "__main__":
    main()
