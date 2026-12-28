"""Replay linked return, guard and ABI proofs generated from the actual image."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from flow import annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.control_bounds import lean_module


def generate(mode, facts, template=None, image=b"", aux=b""):
    source = (HERE / "return_sites" / (template + ".lean.inc")).read_bytes() if template else b""
    return run_checker("release/return_sites", [mode], [image, encoded(facts), source, aux]).decode()


def observations(image, *, batches=None, depths=False):
    # Use the same checked Mach-O and Flow observations as the return certificate.
    # Makoto loads the words directly from image.data, independently of Flow.
    imports, probes = linkage(image)
    layout = dict(base=image.text.addr, file=image.text.offset, imports=sorted(imports),
                  functions=[[pc, len(image._function_bytes(pc))] for pc in image.starts],
                  probes=sorted(probes), batches=batches)
    if depths:
        layout["fatal"] = sorted(pc for pc, sym in imports.items() if sym in ("_exit", "___stack_chk_fail"))
        starts, values = set(image.starts), []
        for start in image.starts:
            depth, _ = annotate(start, words(image._function_bytes(start)), starts, imports, probes)
            values.extend(depth)
        return layout, struct.pack(f"<{len(values)}I", *values)
    return layout, b""


def inventory(mode, image, template, *, batches=None, aux=b""):
    layout, depths = observations(image, batches=batches, depths=mode == "pairs")
    if mode == "pairs":
        aux = depths
    header, source = generate(mode, layout, template, image.data, aux).split("\n", 1)
    return json.loads(header), source


def links(image, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    layout, depths = observations(image, depths=True)
    template = (HERE / "link_marks" / "LinkedReturn.lean.inc").read_bytes()
    source, batches, linked, report = json.loads(run_checker(
        "release/link_marks", [], [image.data, encoded(layout), depths, template]))
    compile_module(out, "Flow", (HERE.parent / "Flow.lean").read_text(), [out])
    compile_module(out, "LinkRegister", (HERE / "link_register.lean.inc").read_text(), [out])
    compile_module(out, "LinkImage", source, [out])

    def check_batch(item):
        index, text = item
        compile_module(out, f"LinkRoutines{index}", text, [out])

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(check_batch, enumerate(batches)))
    proof = compile_module(out, "LinkedReturn", linked, [out])
    result = dict(image_sha256=sha(image.data), proof_sha256=proof, **report,
                  property="at every normal return SP is balanced and X30 equals the incoming link; tail transfers preserve that link",
                  domain="normal instruction flow and ABI calls, private saved return-address slot unaffected by other stores while live")
    write_json(out / "link-register.json", result)
    return result


def check_stores(image, out, paths):
    # Disassemble the exact received bytes. LLVM supplies the independent
    # operand interpretation, Lean independently evaluates the decoder.
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        candidate = Path(scratch) / "candidate.dylib"
        candidate.write_bytes(image.data)
        listing = subprocess.check_output(["xcrun", "llvm-objdump", "--macho", "-d",
                                           "--no-show-raw-insn", "--print-imm-hex", candidate])
    report, sources = inventory("stores", image, "StoreMutations", aux=listing)
    decoded, controls = json.loads(sources)
    proof = compile_module(out, "StoreImage", decoded, paths)
    changed = compile_module(out, "StoreMutations", controls, paths)
    mutations = dict(source_sha256=changed, controls=report.pop("controls"))
    return dict(image_sha256=sha(image.data), **report, source_sha256=proof, mutations=mutations)


def stores(image, out):
    from release.link_slot_memory import compile_model

    out = out.resolve()
    compile_model(out)
    compile_module(out, "StoreEffects", (HERE / "store_effects.lean.inc").read_text(), [out])
    report = check_stores(image, out, [out])
    write_json(out / "store-check.json", report)
    return report


def pairs(image, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    counts, source = inventory("pairs", image, "PairImage")
    sources = {
        "Flow": (HERE.parent / "Flow.lean").read_text(),
        "LinkRegister": (HERE / "link_register.lean.inc").read_text(),
        "GuardModel": "import Flow\n" + (HERE / "guards.lean.inc").read_text(),
        "LinkPair": (HERE / "link_pair.lean.inc").read_text(),
        "PairImage": source,
    }
    digests = {name: compile_module(out, name, src, [out]) for name, src in sources.items()}
    report = dict(image_sha256=sha(image.data), modules=digests, **counts,
                  property="real paired stores and loads implement the saved link-register transition for every stack address, frame pointer, link register and byte memory")
    write_json(out / "link-pairs.json", report)
    return report


def probes(image, guard_report, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    counts, source = inventory("probes", image, "StackProbes", aux=encoded(guard_report))
    lean_module(out, "StackProbes", source)
    report = dict(image_sha256=sha(image.data), **counts,
                  domain="valid private stack, fixed guard prologue and Darwin returning probe ABI")
    write_json(out / "probes.json", report)
    return report


def frames(image, registers, out):
    registers, out = registers.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    raw = (registers / "link-register.json").read_bytes()
    require((registers / "LinkRegister.lean").read_bytes() == (HERE / "link_register.lean.inc").read_bytes() and
            (registers / "Flow.lean").read_bytes() == (HERE.parent / "Flow.lean").read_bytes(),
            "return certificate uses a different instruction model")
    batches = [(int(f.stem.removeprefix("LinkRoutines")),
                [int(i) for i in re.findall(r"^def f(\d+) : Routine", f.read_text(), re.MULTILINE)])
               for f in sorted(registers.glob("LinkRoutines*.lean"))]
    require(sorted(i for _, ids in batches for i in ids) == list(range(len(image.starts))),
            "missing native register-use input")
    counts, source = inventory("frames", image, "PhysicalCalls", batches=[b for b, _ in batches], aux=raw)
    paths = [out, registers]
    modules = {name: compile_module(out, name, (HERE / file).read_text(), paths)
               for name, file in [("CallFrames", "call_frames.lean.inc"), ("RegisterWrites", "register_writes.lean.inc")]}

    def verify(batch):
        n, ids = batch
        name = f"Writes{n}"
        return name, compile_module(out, name, generate("registers", dict(batch=n, ids=ids)), paths)

    with ThreadPoolExecutor(max_workers=2) as pool:
        writes = dict(pool.map(verify, batches))
    modules["PhysicalCalls"] = compile_module(out, "PhysicalCalls", source, paths)
    result = dict(image_sha256=sha(image.data), register_proof=sha(raw), entries=len(image.starts), **counts,
                  modules=modules, register_modules=writes, mutation_controls=["wrong fetched instruction index", "wrong callee frame", "BL changed to B", "wrong displacement", "GPR write redirected to X30"],
                  property="every linked returning trace, including internal tail chains, resumes at the address written or preserved by the actual call instruction",
                  domain=json.loads(raw)["domain"])
    write_json(out / "call-frames.json", result)
    return result


def check_writes(out, paths, count):
    model = compile_module(out, "StoreWriteback", (HERE / "store_writeback.lean.inc").read_text(), paths)
    source = generate("writes", count, "WritebackImage")
    image = compile_module(out, "WritebackImage", source, paths)
    step = compile_module(out, "LinkedStoreStep", (HERE / "linked_store_step.lean.inc").read_text(), paths)
    return dict(model_sha256=model, image_proof_sha256=image, step_proof_sha256=step, entries=count)


def call_loans(slots, progress, guards):
    physical = progress/'physical-returns'
    calls = slots/'calls-complete'
    joint = calls/'joint'
    out = slots/'physical-call-windows'
    out.mkdir(exist_ok=True)
    proof = json.loads((physical/'physical-returns.json').read_bytes())
    receipt = (calls / "link-slot-call-loans.json").read_bytes()
    abi = json.loads(receipt)
    coverage = json.loads((joint / "call-footprints.json").read_bytes())
    inputs = {}
    for name, expected in proof['inputs'].items():
        files = [p for p in sorted(progress.glob('*/'+name)) if sha(p.read_bytes()) == expected]
        require(files, 'missing physical return dependency '+name)
        inputs[name] = files[0]
    reg = inputs['link-register.json']
    routines = json.loads(reg.read_bytes())['routines']
    facts = dict(image_sha256=proof["image_sha256"], coverage=coverage, starts=[r["start"] for r in routines])
    source = generate("loans", facts, image=(joint / "AllCallLoans.lean").read_bytes(), aux=receipt)
    paths = [out, physical, inputs['call-frames.json'].parent, inputs['link-pairs.json'].parent,
             reg.parent, guards/'update', joint, calls, slots/'arguments-complete', slots/'direct-qualified']
    model = compile_module(out, 'PhysicalCallLoans', (HERE/'physical_call_loans.lean.inc').read_text(), paths)
    linked = compile_module(out, "LinkedCallWindows", source, paths)
    result = dict(image_sha256=proof['image_sha256'], core_sha256=abi['core_sha256'],
                  model_sha256=model, linked_proof_sha256=linked, call_sites=coverage['call_sites'],
                  fixed_abi_arguments=coverage['arguments'], calls_with_multiple_loans=coverage['calls_with_multiple_loans'],
                  physical_returns_sha256=sha((physical/'physical-returns.json').read_bytes()),
                  call_footprints_sha256=sha((joint/'call-footprints.json').read_bytes()))
    write_json(out/'physical-call-loans.json', result)
    return result


def run(image, registers, pairs, frames, guard, out):
    regs, pair, frame, guard, out = (p.resolve() for p in (registers, pairs, frames, guard, out))
    out.mkdir(parents=True, exist_ok=True)
    paths = [out, frame, pair, regs, guard]
    reports = [regs/"link-register.json", pair/"link-pairs.json", frame/"call-frames.json"]
    records = [json.loads(p.read_bytes()) for p in reports]
    require(all(r["image_sha256"] == sha(image.data) for r in records), "mixed physical return inputs")
    require(records[2]["register_proof"] == sha(reports[0].read_bytes()), "different certified frame table")
    require((pair/"GuardModel.lean").read_bytes().rstrip(b"\n") == (guard/"GuardModel.lean").read_bytes().rstrip(b"\n"),
            "stack memory checkers use different word interpretations")
    models = {"LinkSlotMemory": "link_slot_memory.lean.inc", "StoreEffects": "store_effects.lean.inc",
              "PhysicalReturns": "physical_returns.lean.inc"}
    digests = {name: compile_module(out, name, (HERE / f).read_text(), paths) for name, f in models.items()}
    stores = check_stores(image, out, paths)
    writebacks = check_writes(out, paths, len(records[0]["routines"]))
    result = dict(image_sha256=sha(image.data), modules=digests, store_operands=stores, store_writebacks=writebacks, inputs={f.name:sha(f.read_bytes()) for f in reports},
                  entries=len(records[0]["routines"]), returns=records[0]["counts"]["returns"],
                  calls=records[2]["direct_calls"], tails=records[2]["tail_calls"],
                  property="observed updates of physical register and byte memory preserve each linked continuation",
                  domain="normal execution, nonwrapping frame addresses, stores and ABI calls respecting the live eight-byte spill footprint")
    write_json(out/"physical-returns.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("pairs", "probes", "frames", "loans", "stores", "links"))
    parser.add_argument("paths", nargs="+", type=Path)
    a = parser.parse_args()
    expected = {None: 6, "pairs": 2, "stores": 2, "links": 2, "probes": 3, "frames": 3, "loans": 3}
    if len(a.paths) != expected[a.stage]:
        parser.error(f"expected {expected[a.stage]} paths")
    if a.stage == "loans":
        print(call_loans(*a.paths))
    else:
        img = Image(a.paths[0])
        if a.stage == "pairs":
            report = pairs(img, a.paths[1])
            print(report["save"], report["restore"])
        elif a.stage == "links":
            print(links(img, a.paths[1])["counts"])
        elif a.stage == "stores":
            print(stores(img, a.paths[1])["by_opcode"])
        elif a.stage == "probes":
            probes(img, json.loads(a.paths[1].read_bytes()), a.paths[2])
        elif a.stage == "frames":
            print(frames(img, *a.paths[1:]))
        else:
            print(run(img, *a.paths[1:]))
