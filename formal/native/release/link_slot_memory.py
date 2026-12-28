"""Check stack writes and writable arguments against the saved link register in a Darwin AArch64 image."""
import argparse
import json
import struct
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from core_closed import abi_layout
from core_expr import Unsupported
from flow import PIN, linkage, words
from literal_io import formatter_cache
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.control_bounds import lean_module
from utf8 import Routine


def proposed_kind(w):
    """Independent proposal used by the remaining per-family footprint observers."""
    if (w >> 25 & 15) not in (4, 6, 12, 14):
        return 'idle'
    direct = (w >> 5 & 31) in (29, 31)
    if w & 0x3a000000 == 0x28000000:
        if w & (1 << 22):
            return 'idle'
        if w & 0x3f == 0x3d and w >> 10 & 31 == 30 and w >> 30 == 2 and direct and not w & (1 << 26):
            return 'save'
    elif w & 0x3b000000 in (0x39000000, 0x38000000):
        if (w >> 22 & (1 if w & (1 << 26) else 3)) != 0:
            return 'idle'
    else:
        return 'idle'
    return 'stackStore' if direct else 'indirect'


def runs(start, values):
    return [(start + 4 * i, val) for i, val in enumerate(values) if not i or val != values[i-1]]


def compile_model(out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    search = [out]
    compile_module(out, 'Flow', (HERE.parent/'Flow.lean').read_text(), search)
    compile_module(out, 'GuardModel', 'import Flow\n' + (HERE/'guards.lean.inc').read_text(), search)
    compile_module(out, 'LinkRegister', (HERE/'link_register.lean.inc').read_text(), search)
    return compile_module(out, 'LinkSlotMemory', (HERE/'link_slot_memory.lean.inc').read_text(), search)


def run(image, out):
    from release.physical_returns import observations

    out = out.resolve()
    search = [out]
    model = compile_model(out)
    layout, depths = observations(image, depths=True)
    require(len(depths) == image.text.size, "incomplete linked image")
    groups, package, rows = json.loads(run_checker(
        "release/link_marks", [], [image.data, encoded(layout), depths], trailing=["--stack"]))

    def certify(item):
        index, source = item
        name = f"LinkSlotWords{index}"
        return name, compile_module(out, name, source, search)

    with ThreadPoolExecutor(max_workers=3) as pool:
        proofs = dict(pool.map(certify, enumerate(groups)))
    aggregate = compile_module(out, "AllLinkedStackWords", package, search)
    controls = (HERE / "link_marks" / "LinkSlotMutationChecks.lean.inc").read_text()
    mutations = compile_module(out, "LinkSlotMutationChecks", controls, search)
    report = dict(image_sha256=sha(image.data), model_sha256=model, **rows, proof_modules=proofs,
                  package_proof_sha256=aggregate, mutation_proof_sha256=mutations, rejected_mutations=3)
    write_json(out / "link-slot-memory.json", report)
    return report


def abi_parameters(core, fn):
    fields = []
    for arg in fn['params']:
        mode = arg['mode']
        if mode == 'Ghost':
            fields.append(['Ghost'])
            continue
        ty = fn['locals'][arg['local']]['ty']
        if isinstance(ty, dict) and 'Slice' in ty:
            fields.append(['Slice', 0])
            continue
        try:
            fields.append([mode, abi_layout(core, ty).size])
        except Unsupported:
            fields.append(['Unknown'])
            break
    return abi_layout(core, fn['ret']).size, fields


def argument_layout(image, core):
    from release.physical_returns import observations
    entries = image.core_entries(core)
    private = image.address(formatter_cache(core))
    require(private in image.starts and private not in {pc for pc, _ in entries.values()},
            'missing private literal specialization')
    layout, depths = observations(image, depths=True)
    routines = [[pc, *abi_parameters(core, core['fns'][i])] for i, (pc, _) in entries.items()]
    layout['names'] = [[pc, '::'.join(core['fns'][i]['name'][k] for k in ('module','name'))]
                       for i, (pc, _) in entries.items()]
    layout['sizes'] = json.loads(run_checker("release/link_marks", ["--abi"],
                                             [encoded(dict(routines=routines, formatter=private))]))
    return layout, depths


def argument_stores(image, corepath, direct, out):
    direct, out = direct.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    core_raw = corepath.read_bytes()
    core = json.loads(core_raw)
    image_hash = sha(image.data)
    receipt = json.loads((direct / 'link-slot-memory.json').read_bytes())
    require(receipt['image_sha256'] == image_hash, 'stack-word image mismatch')
    search = [out, direct]
    model = compile_module(out, 'SlotArguments', (HERE/'link_slot_memory_arguments.lean.inc').read_text(), search)
    layout, depths = argument_layout(image, core)
    templates = HERE / "link_marks"
    environment, groups, rows, physical, flags, controls = json.loads(run_checker(
        "release/link_marks", [], [image.data, encoded(layout), depths],
        trailing=[templates / "StoreRoutine.lean.inc", "--stores",
                  templates / "PhysicalStore.lean.inc", templates / "FlagOrigins.lean.inc"]))
    compile_module(out, 'SlotArgumentEnv', environment, search)

    def certify(item):
        index, source = item
        name = f'SlotArgumentRoutines{index}'
        return name, compile_module(out, name, source, search)

    with ThreadPoolExecutor(max_workers=2) as pool:
        proofs = dict(pool.map(certify, enumerate(groups)))
    memory = compile_module(out, 'StoreEffects', (HERE/'store_effects.lean.inc').read_text(), search)
    stores = compile_module(out, 'SlotArgumentStore', (HERE/'slot_argument_store.lean.inc').read_text(), search)
    proof = compile_module(out, 'ArgumentPhysicalStores', physical, search)
    comparisons = compile_module(out, 'ConditionalCompareOrigins', controls, search)
    report = dict(image_sha256=image_hash, core_sha256=sha(core_raw), model_sha256=model, proof_modules=proofs,
                  conditional_compares=dict(source_sha256=comparisons, **flags),
                  physical_stores=dict(byte_model_sha256=memory, store_model_sha256=stores, proof_sha256=proof),
                  **rows)
    write_json(out/'link-slot-arguments.json', report)
    return report


def verify_joint(calls, arguments, direct):
    """Join every fixed argument of a call using the callee's full ABI size table."""
    receipt = (calls/'link-slot-call-loans.json').read_bytes()
    record = json.loads(receipt)
    out = calls/'joint'
    out.mkdir(exist_ok=True)
    paths = [out,calls,arguments,direct]
    model = compile_module(out, 'SlotCallJoint', (HERE/'slot_call_joint.lean.inc').read_text(), paths)
    template = HERE / "link_marks" / "CallJoint.lean.inc"
    controls, source = json.loads(run_checker("release/link_marks", ["--joint"], [receipt], trailing=[template]))
    imports = record['proof_modules']
    for module, expected in {**imports,'SlotCallTypes':record['abi_table_sha256'],
                             'SlotCallLoans':record['model_sha256']}.items():
        require(sha((calls/(module+'.lean')).read_bytes()) == expected, 'changed call proof '+module)
    proof = compile_module(out, 'AllCallLoans', source, paths)
    require(not record['unverified_fixed_arguments'], 'incomplete fixed call argument coverage')
    result = dict(image_sha256=record['image_sha256'], core_sha256=record['core_sha256'],
                  source_receipt_sha256=sha(receipt), model_sha256=model, proof_sha256=proof,
                  call_sites=record['call_sites'], arguments=record['checked_arguments'], **controls)
    write_json(out/'call-footprints.json',result)
    return result


def calls(image, corepath, direct, arguments, out):
    direct, arguments, out = direct.resolve(), arguments.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    raw = corepath.read_bytes()
    core = json.loads(raw)
    stamp = json.loads((arguments/'link-slot-arguments.json').read_bytes())
    require(sha(raw) == stamp['core_sha256'] and sha(image.data) == stamp['image_sha256'],
            'call loans use another image or Core schema')
    dependencies = [out, arguments, direct]
    model = compile_module(out, 'SlotCallLoans', (HERE/'link_slot_memory_calls.lean.inc').read_text(), dependencies)
    layout, depths = argument_layout(image, core)
    template = HERE / "link_marks" / "CallRoutine.lean.inc"
    abi, groups, rows = json.loads(run_checker("release/link_marks", [], [image.data, encoded(layout), depths],
                                               trailing=[template, "--calls"]))
    env_hash = compile_module(out, 'SlotCallTypes', abi, dependencies)

    def certify(item):
        index, source = item
        name = f'SavedSlotCalls{index}'
        return name, compile_module(out, name, source, dependencies)

    with ThreadPoolExecutor(max_workers=2) as pool:
        proofs = dict(pool.map(certify, enumerate(groups)))
    report = dict(image_sha256=stamp['image_sha256'], core_sha256=stamp['core_sha256'], model_sha256=model,
                  abi_table_sha256=env_hash, proof_modules=proofs, **rows)
    write_json(out/'link-slot-call-loans.json', report)
    verify_joint(out, arguments, direct)
    return report


def aliases(image, direct, arguments, out):
    """Certify stack-relative alternatives not already in the argument proof."""
    from release.physical_returns import observations

    direct, arguments, out = (p.resolve() for p in (direct, arguments, out))
    out.mkdir(parents=True, exist_ok=True)
    report = json.loads((arguments / "link-slot-arguments.json").read_bytes())
    require(report["image_sha256"] == sha(image.data), "wrong argument candidate")
    layout, depths = observations(image, depths=True)
    layout["already"] = sorted({s["pc"] for r in report["routines"] for s in r["writes"]})
    template = HERE / "link_marks" / "Aliases.lean.inc"
    rows, source = json.loads(run_checker("release/link_marks", [], [image.data, encoded(layout), depths],
                                          trailing=[template, "--aliases"]))
    paths = [out, arguments, direct]
    model = compile_module(out, "SlotStackAliases", (HERE / "link_slot_memory_aliases.lean.inc").read_text(), paths)
    proof = compile_module(out, "LinkedStackAliases", source, paths)
    receipt = dict(image_sha256=report["image_sha256"], model_sha256=model, proof_sha256=proof, **rows)
    write_json(out / "link-slot-aliases.json", receipt)
    return receipt


def copy_inputs(image, core, out):
    """Keep the copy observer and its separately replayed symbolic proof."""
    import text_copy

    entries = image.core_entries(core)
    imports, _ = linkage(image)
    memcpy, = [pc for pc, name in imports.items() if name == "_memcpy"]
    data = dict(image_sha256=sha(image.data))
    bodies = []
    for folder, full in (("payload", True), ("text", False)):
        target = out / folder
        target.mkdir(parents=True, exist_ok=True)
        checked = text_copy.run(image, core, target, full_source=full)
        pc, raw = entries[checked["id"]]
        code = words(raw)
        bodies.append(raw)
        rows = []
        for positive in (False, True):
            branches = []
            decls, goals, seen, effect = text_copy.trace(code, pc, imports, positive, full,
                                                        branch_conditions=branches)
            rows.append([decls, len(goals), sorted(seen), effect, branches])
        data[folder] = dict(pc=pc, memcpy=memcpy, domain=checked["domain"], rows=rows)
    return data, bodies


def copy_progress(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    data, bodies = copy_inputs(image, core, out)
    inputs = [out / folder / "CopyCandidate.lean" for folder in ("payload", "text")]
    payload, text, report = json.loads(run_checker("release/copy_paths", ["progress"], [encoded(data), *bodies],
                                                   trailing=[*inputs, HERE / "copy_paths/walk.lean.inc"]))
    for folder, name, source in (("payload", "payload::copy_bytes", payload), ("text", "text::copy", text)):
        target = out / folder
        entry = report["entries"][name]
        require(sha((target / "CopyCandidate.lean").read_bytes()) == entry["symbolic_path_sha256"],
                "changed copy candidate")
        log = target / "copy-progress-lean.log"
        try:
            digest = compile_module(target, "CopyProgress", source, [target, out, PIN / ".lake/build/lib/lean"])
        except ValueError as err:
            log.write_text(str(err))
            raise
        (target / "CopyProgress-axioms.log").replace(log)
        require(digest == entry["proof_sha256"], "changed copy walk")
    write_json(out / "copy-progress.json", report)
    return report


def copy_slots(image, corepath, out):
    import text_object

    out = out.resolve()
    core_raw = corepath.read_bytes()
    core = json.loads(core_raw)
    data, bodies = copy_inputs(image, core, out)
    data["core_sha256"] = sha(core_raw)
    target = out / "assign"
    target.mkdir(parents=True, exist_ok=True)
    text_object.run(image, core, target, release=True)
    names = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)
    pc, raw = entries[names["text", "assign"]]
    validator, _ = entries[names["simdutf8", "valid_utf8"]]
    routine = Routine(pc, raw)
    observed = {}
    text_object.release_assign(routine, validator, linkage(image)[0], observed)
    data["assign"] = dict(pc=pc, validator=validator, shift=observed["shift"], used=observed["used"],
                          seen=sorted(routine.seen))
    payload, text, assign, report = json.loads(run_checker("release/copy_paths", ["slots"],
        [encoded(data), *bodies, raw], trailing=[HERE / "copy_paths/assign.lean.inc"]))
    for folder, name, module, source in (("payload", "payload::copy_bytes", "CopySlot", payload),
                                         ("text", "text::copy", "CopySlot", text),
                                         ("assign", "text::assign", "AssignSlot", assign)):
        target = out / folder
        digest = compile_module(target, module, source, [target, PIN / ".lake/build/lib/lean"])
        require(digest == report["entries"][name]["proof_sha256"], "changed copy slot source")
    write_json(out / "link-slot-copies.json", report)
    return report


def array_slots(image, corepath, out):
    from release import array_read_progress

    raw = corepath.read_bytes()
    core = json.loads(raw)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        read = pool.submit(array_read_progress.run, image, core, out)
        write = pool.submit(array_read_progress.run_writer, image, core, out)
        compile_model(out)
        compile_module(out, "SlotArguments", (HERE / "link_slot_memory_arguments.lean.inc").read_text(), [out])
        read, write = read.result(), write.result()

    def observation(name, progress):
        index, = [i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "payload", "name": name}]
        pc, body = image.core_entries(core)[index]
        require(image.read(pc, len(body)) == body, "array body changed")
        static = [i for i, op in enumerate(words(body)) if proposed_kind(op) == "indirect"]
        return body, dict(pc=pc, static=static, progress=progress)

    reader, r = observation("read_array", read)
    writer, w = observation("write_array", write)
    # The separately invoked Compact path must reject this specific
    # changed input for the operand mismatch recorded by the Lean control.
    bad = bytearray(writer)
    bad[4*41+2] = (bad[4*41+2] & ~31) | 8
    try:
        run_checker("release/array_paths", ["compact"], [bad])
    except ValueError as failed:
        require(str(failed) == "incorrect register or buffer offset", "unrelated writer mutation failure")
    else:
        raise ValueError("Compact one-past-end mutation accepted")
    data = encoded(dict(reader=r, writer=w, core_sha256=sha(raw), image_sha256=sha(image.data),
                        changed=int.from_bytes(bad[164:168], "little")))
    template = HERE / "link_slot_memory_arrays.lean.inc"
    source, report = json.loads(run_checker("release/array_paths", ["slots"], [reader, writer, data],
                                            trailing=[template]))
    digest = compile_module(out, "ArrayStoreWindows", source, [out])
    require(digest == report["proof_sha256"], "changed array slot source")
    report["olean_sha256"] = sha((out / "ArrayStoreWindows.olean").read_bytes())
    write_json(out / "link-slot-arrays.json", report)
    return report


def assign_progress(image, core, out, utf8, control, *, vector=None, scalar=None):
    from release.acyclic_progress import get_report
    from text_object import bind, release_assign

    out, utf8, control = out.resolve(), utf8.resolve(), control.resolve()
    vector = (vector or utf8 / "vector").resolve()
    scalar = (scalar or utf8 / "scalar").resolve()
    out.mkdir(parents=True, exist_ok=True)
    bind(core)
    rows = {"::".join(core["fns"][i]["name"][key] for key in ("module", "name")): pair
            for i, pair in image.core_entries(core).items()}
    pc, code = rows["text::assign"]
    validator, _ = rows["simdutf8::valid_utf8"]
    checksum = sha(image.data)
    info = get_report(utf8, "utf8-complete.json", checksum)
    require(info["start"] == validator and info["source_sha256"] == sha((utf8 / "Utf8Complete.lean").read_bytes()),
            "stale UTF-8 proof")
    get_report(vector, "utf8-progress.json", checksum)
    get_report(scalar, "utf8-scalar-progress.json", checksum)
    get_report(control, "bounds.json", checksum)
    imports, _ = linkage(image)
    memcpy, = [p for p, name in imports.items() if name == "_memcpy"]
    release_assign(Routine(pc, code), validator, imports, {})
    returning = sorted(p for p, name in imports.items() if name not in {"___stack_chk_fail", "_exit"})
    data = encoded(dict(pc=pc, validator=validator, memcpy=memcpy, imports=returning,
                        image_sha256=checksum, bound=info["main_instruction_bound"]))
    templates = [HERE / "text_assign_progress.lean.inc", HERE / "copy_paths/assignment_audit.lean.inc"]
    source, report = json.loads(run_checker("release/copy_paths", ["assign"], [data, code], trailing=templates))
    print("Caller instructions for oversized, invalid, empty and copied strings:",
          report["entries"]["text::assign"]["caller_path_lengths"], flush=True)
    digest = compile_module(out, "TextAssign", source, [out, utf8, vector, scalar, control])
    require(digest == report["proof_sha256"], "changed Text assignment proof")
    write_json(out / "text-assign-progress.json", report)
    return report


class AtInstruction(Routine):
    def get(self, offset):
        self.pc = self.base + offset
        return super().get(offset)


def replay_stores(data, mode, templates, module, direct, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source, report = json.loads(run_checker("release/slot_paths", [mode], [encoded(data)], trailing=templates))
    require(all(report[key] == data[key] for key in ("image_sha256", "core_sha256")), "changed store inputs")
    digest = compile_module(out, module, source, [out, direct.resolve()])
    require(digest == report["proof_sha256"], "changed store proof")
    write_json(out / f"link-slot-{mode}.json", report)
    return report


def tag_slots(image, corepath, direct, out):
    from span_calls import Caller, bind

    class TagTrace(Caller):
        def extra(self, word):
            if word & 0xffe0fc00 == 0x38206800:
                self.indexed.append(self.routine.pc)
            # Caller checks that the operands are the output base and
            # cursor, and that the cursor is strictly below capacity.
            return super().extra(word)

    raw = corepath.read_bytes()
    core = json.loads(raw)
    ids = bind(core)
    entries = image.core_entries(core)
    targets = dict(put=entries[ids["payload", "put_span"]][0], get=entries[ids["payload", "get_prefix"]][0],
                   utf=entries[ids["simdutf8", "valid_utf8"]][0])
    rows = []
    for module, name, cases in json.loads(run_checker("release/slot_paths", ["cases"], [])):
        r = AtInstruction(*entries[ids[module, name]])
        events = []
        for args in cases:
            trace = TagTrace(module, name, *args)
            trace.routine, trace.indexed = r, []
            trace.exec(r, targets)
            trace.verify()
            events.append(trace.indexed)
        rows.append([r.base, r.words, sorted(r.seen), events])
    data = dict(image_sha256=sha(image.data), core_sha256=sha(raw), rows=rows)
    templates = [HERE / "slot_paths/tag_model.lean.inc", HERE / "slot_paths/tag.lean.inc"]
    return replay_stores(data, "tags", templates, "TagWriteSlots", direct, out)


def prefix_slots(image, corepath, direct, out):
    from field_marks import bind as bind_fields
    from length_write import core_binding, width_partition_lemmas
    from release import fields, memory_domains, span_writer_result
    from span_calls import bind

    class FieldStores(fields.FieldTrace):
        def store(self, offset, value, width, continuation=False):
            self.rows.append((self.routine.pc, offset.term, str(width)))
            super().store(offset, value, width, continuation)

    raw = corepath.read_bytes()
    core = json.loads(raw)
    core_binding(core)
    bind_fields(core)
    ids = bind(core)
    entries = image.core_entries(core)
    imports, _ = linkage(image)
    routines = []
    for module, name in (("payload", "finish_field"), ("payload", "put_span"), ("text", "write")):
        r = AtInstruction(*entries[ids[module, name]])
        record = dict(pc=r.base, code=r.words,
                      static=[4*i for i, w in enumerate(r.words) if proposed_kind(w) == "indirect"])
        if name == "finish_field":
            rows = []
            for layout, width, region in fields.field_cases():
                trace = FieldStores(layout, width, region)
                trace.routine, trace.rows = r, []
                fields.execute(r, imports, trace)
                rows.append([layout, width, region, trace.hypotheses(), list(trace.guards), trace.rows,
                             bool(trace.moves), trace.reserved, trace.extra, sorted(r.seen)])
            record.update(rows=rows, partitions=[fields.PARTITION, *width_partition_lemmas()])
        else:
            text = module == "text"
            span_writer_result.preflight(r, text)
            seen, paths = span_writer_result.prefix_paths("text" if text else "span", r.words)
            r.seen.update(seen)
            fixed = []
            if text:
                operands = struct.pack("<4I", *(r.get(pc) for pc in (0x104, 0x10c, 0x110, 0x114)))
                fixed = json.loads(run_checker("release/link_marks", ["--decode"], [operands]))
            span_writer_result.copy_tail(r, text, imports)
            site = 0x224 if text else 0x1d0
            calls = [memory_domains.bulk_path(r, text, positive, site, predicates=True) for positive in (False, True)]
            record.update(paths=paths, fixed=fixed, calls=calls)
        record["seen"] = sorted(r.seen)
        routines.append(record)
    data = dict(image_sha256=sha(image.data), core_sha256=sha(raw), routines=routines)
    templates = [HERE.parent / "LengthWrite.lean.inc", HERE / "slot_paths/prefix_model.lean.inc"]
    return replay_stores(data, "prefixes", templates, "PrefixSlots", direct, out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path); parser.add_argument('out', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--copy-progress', type=Path, metavar='CORE', help='check slice copy return bounds')
    mode.add_argument('--copy-slots', type=Path, metavar='CORE', help='check slice copy and Text assignment stores')
    mode.add_argument('--array-slots', type=Path, metavar='CORE', help='check array reader and writer stores')
    mode.add_argument('--assign-progress', nargs=3, type=Path, metavar=('CORE', 'UTF8', 'CONTROL'),
                      help='check Text assignment with its linked validator and control bounds')
    mode.add_argument('--arguments', nargs=2, type=Path, metavar=('CORE', 'DIRECT'),
                      help='check indirect stores to incoming ABI loans and the private stack')
    mode.add_argument('--calls', nargs=3, type=Path, metavar=('CORE', 'DIRECT', 'ARGUMENTS'),
                      help='check all fixed extents at each call site')
    mode.add_argument('--aliases', nargs=2, type=Path, metavar=('DIRECT', 'ARGUMENTS'),
                      help='check stores through finite stack aliases after joins')
    mode.add_argument('--tag-slots', nargs=2, type=Path, metavar=('CORE', 'DIRECT'), help='check indexed tag stores')
    mode.add_argument('--prefix-slots', nargs=2, type=Path, metavar=('CORE', 'DIRECT'), help='check field and prefix stores')
    parser.add_argument('--vector', type=Path, help='vector proof directory for --assign-progress')
    parser.add_argument('--scalar', type=Path, help='scalar proof directory for --assign-progress')
    args = parser.parse_args()
    if (args.vector or args.scalar) and not args.assign_progress:
        parser.error('--vector and --scalar apply only to --assign-progress')
    image = Image(args.image)
    if args.copy_progress:
        print(copy_progress(image, json.loads(args.copy_progress.read_bytes()), args.out)["entries"])
    elif args.copy_slots:
        report = copy_slots(image, args.copy_slots, args.out)
        print({n: len(r["indirect_store_pcs"]) for n, r in report["entries"].items()})
    elif args.array_slots:
        print(array_slots(image, args.array_slots, args.out)['entries'])
    elif args.assign_progress:
        core, utf8, control = args.assign_progress
        print(assign_progress(image, json.loads(core.read_bytes()), args.out, utf8, control,
                              vector=args.vector, scalar=args.scalar)['entries'])
    elif args.arguments:
        report = argument_stores(image, *args.arguments, args.out)
        print(report['indirect_stores'], report['private_stack'], report['incoming_loan'], len(report['routines']))
    elif args.calls:
        report = calls(image, *args.calls, args.out)
        print(report['checked_arguments'], report['call_sites'], report['local_stack'],
              len(report['unverified_fixed_arguments']))
    elif args.aliases:
        report = aliases(image, *args.aliases, args.out)
        print(len(report['additional_store_pcs']), len(report['routines']))
    elif args.tag_slots:
        rows = tag_slots(image, *args.tag_slots, args.out)["entries"]
        print(sum(r["cases"] for r in rows), sum(len(r["store_pcs"]) for r in rows))
    elif args.prefix_slots:
        rows = prefix_slots(image, *args.prefix_slots, args.out)["entries"]
        print({n: len(r["indirect_store_pcs"]) for n, r in rows.items()})
    else:
        result = run(image, args.out)
        print(result['entries'], result['instructions'], result['store_kinds'])
