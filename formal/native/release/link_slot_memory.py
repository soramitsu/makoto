"""Check stack writes and writable arguments against the saved link register in a Darwin AArch64 image."""
import argparse
import json
import struct
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from core_closed import abi_layout
from core_expr import Unsupported
from macho import PIN, linkage, words
from core_binding import formatter_cache
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, lean_module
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
    from native_suite import return_observations

    out = out.resolve()
    search = [out]
    model = compile_model(out)
    layout, depths = return_observations(image)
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
    from native_suite import return_observations
    entries = image.core_entries(core)
    private = image.address(formatter_cache(core))
    require(private in image.starts and private not in {pc for pc, _ in entries.values()},
            'missing private literal specialization')
    layout, depths = return_observations(image)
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
    from native_suite import return_observations

    direct, arguments, out = (p.resolve() for p in (direct, arguments, out))
    out.mkdir(parents=True, exist_ok=True)
    report = json.loads((arguments / "link-slot-arguments.json").read_bytes())
    require(report["image_sha256"] == sha(image.data), "wrong argument candidate")
    layout, depths = return_observations(image)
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


def copy_trace(code, pc, imports, positive, full):
    metadata = encoded(dict(pc=pc, imports=sorted(imports.items()), payload=full))
    mode = "positive" if positive else "zero"
    return json.loads(run_checker("text_copy", [mode], [metadata, code]))


def copy_inputs(image, core, out):
    """Keep the copy observer and its separately replayed symbolic proof."""
    from native_suite import copy_proof

    entries = image.core_entries(core)
    imports, _ = linkage(image)
    memcpy, = [pc for pc, name in imports.items() if name == "_memcpy"]
    data = dict(image_sha256=sha(image.data))
    bodies = []
    for folder, full in (("payload", True), ("text", False)):
        target = out / folder
        target.mkdir(parents=True, exist_ok=True)
        checked = copy_proof(image, core, target, full_source=full)
        pc, raw = entries[checked["id"]]
        bodies.append(raw)
        rows = []
        for positive in (False, True):
            decls, goals, seen, effect, branches = copy_trace(raw, pc, imports, positive, full)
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
    from native_suite import text_assignment, text_object

    out = out.resolve()
    core_raw = corepath.read_bytes()
    core = json.loads(core_raw)
    data, bodies = copy_inputs(image, core, out)
    data["core_sha256"] = sha(core_raw)
    target = out / "assign"
    target.mkdir(parents=True, exist_ok=True)
    text_object(image, core, target, release=True)
    names = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)
    pc, raw = entries[names["text", "assign"]]
    validator, _ = entries[names["simdutf8", "valid_utf8"]]
    routine = Routine(pc, raw)
    assignment = text_assignment(routine, validator, imports=linkage(image)[0])
    observed = assignment["observed"]
    data["assign"] = dict(pc=pc, validator=validator, shift=observed["shift"], used=observed["used"],
                          seen=assignment["seen"])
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


def array_plan(routine, mode):
    data = struct.pack(f'<{len(routine.words)}I', *routine.words)
    lanes, seen = json.loads(run_checker('release/array_plans', [mode], [data]))
    routine.seen.update(seen)
    return lanes


def array_containers(image, core, out):
    # Keep the separate interpreter for encoder state and delegation.
    from native_suite import array_proofs
    return array_proofs(image, core, out, array_plan)


def array_progress(image, core, out, *, write=False, payload=None):
    from core_binding import binding_digest

    kind = 'encoder' if payload is not None else 'writer' if write else 'reader'
    index, child, digest, fragment = json.loads(
        run_checker('release/array_paths', [kind + '-core'], [encoded(core)]))
    entries = image.core_entries(core)
    pc, body = entries[index]
    metadata = dict(pc=pc, image_sha256=sha(image.data), core_bound=binding_digest(core, fragment))
    out = Path(out).resolve()
    paths = [out]
    operands = []
    if payload is not None:
        payload = payload.resolve()
        paths.append(payload)
        metadata['target'], callee = entries[child]
        operands.append(callee)
        mode, module, name = 'bound-encoder', 'EncoderArray', 'encoder-array'
        files = (payload/'array-write-progress.json', payload/'ArrayWriteProgress.lean',
                 payload/'ArrayWriteProgress.olean', HERE/'encoder_array_progress.lean.inc',
                 HERE/'array_paths/encoder.lean.inc')
    else:
        routine = Routine(pc, body)
        direction = 'write' if write else 'read'
        metadata['lanes'] = array_plan(routine, direction)
        if not write:
            metadata.update(core_routine_sha256=digest, seen=sorted(routine.seen))
        mode = 'bound-writer' if write else 'reader'
        name, module = 'array-' + direction, 'Array' + direction.title() + 'Progress'
        model = 'array_' + direction + '_progress'
        files = (HERE/(model + '.lean.inc'), HERE/(model + '_machine.lean.inc'),
                 HERE/'array_paths'/('completion.lean.inc' if write else 'reader.lean.inc'))
    source, report = json.loads(run_checker('release/array_paths', [mode],
                                           [body, encoded(metadata), *operands], trailing=files))
    out.mkdir(parents=True, exist_ok=True)
    report['proof_sha256'] = compile_module(out, module, source, paths)
    report['olean_sha256'] = sha((out/(module + '.olean')).read_bytes())
    write_json(out/(name + '-progress.json'), report)
    return report


def array_slots(image, corepath, out):

    raw = corepath.read_bytes()
    core = json.loads(raw)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        read = pool.submit(array_progress, image, core, out)
        write = pool.submit(array_progress, image, core, out, write=True)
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
    from native_suite import bind_text, text_assignment

    out, utf8, control = out.resolve(), utf8.resolve(), control.resolve()
    vector = (vector or utf8 / "vector").resolve()
    scalar = (scalar or utf8 / "scalar").resolve()
    out.mkdir(parents=True, exist_ok=True)
    bind_text(core)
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
    text_assignment(Routine(pc, code), validator, imports=imports)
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
    from release.span_writer_result import bind

    raw = corepath.read_bytes()
    core = json.loads(raw)
    ids = bind(core)
    entries = image.core_entries(core)
    targets = dict(put=entries[ids["payload", "put_span"]][0], get=entries[ids["payload", "get_prefix"]][0],
                   utf=entries[ids["simdutf8", "valid_utf8"]][0])
    rows = []
    for module, name, cases in json.loads(run_checker("release/slot_paths", ["cases"], [])):
        r = Routine(*entries[ids[module, name]])
        packet = dict(module=module, name=name, args=cases, target=targets, base=r.base, code=r.words)
        events, seen, valid = json.loads(run_checker("checked_calls", ["tags"], [encoded(packet)]))
        require(valid, "tag store replay failed")
        rows.append([r.base, r.words, seen, events])
    data = dict(image_sha256=sha(image.data), core_sha256=sha(raw), rows=rows)
    templates = [HERE / "slot_paths/tag_model.lean.inc", HERE / "slot_paths/tag.lean.inc"]
    return replay_stores(data, "tags", templates, "TagWriteSlots", direct, out)


def field_observation(r, imports):
    cases = run_checker("release/field_paths", ["cases"], [])
    raw = struct.pack(f"<{len(r.words)}I", *r.words)
    metadata = encoded(dict(base=r.base, imports=sorted(imports.items())))
    result = json.loads(run_checker("release/field_trace", ["observe"], [metadata, raw, cases]))
    r.seen.update(result["seen"])
    return result


def field_partitions():
    from native_suite import width_partition_lemmas
    return [(HERE / "field_paths/partition.lean.inc").read_text(), *width_partition_lemmas()]


def field_lemmas(r, imports):
    rows = field_observation(r, imports)["guards"]
    lemmas = json.loads(run_checker("release/field_paths", ["guards"], [encoded(rows)]))
    return [*field_partitions(), *lemmas]


def prefix_slots(image, corepath, direct, out):
    from native_suite import bind_buffers
    from native_suite import bind_writer
    from release import span_writer_result
    from release.span_writer_result import bind

    raw = corepath.read_bytes()
    core = json.loads(raw)
    bind_writer(core)
    bind_buffers("fields", core)
    ids = bind(core)
    entries = image.core_entries(core)
    imports, _ = linkage(image)
    routines = []
    for module, name in (("payload", "finish_field"), ("payload", "put_span"), ("text", "write")):
        r = AtInstruction(*entries[ids[module, name]])
        record = dict(pc=r.base, code=r.words,
                      static=[4*i for i, w in enumerate(r.words) if proposed_kind(w) == "indirect"])
        if name == "finish_field":
            record.update(rows=field_observation(r, imports)["stores"], partitions=field_partitions())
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
            calls = [bulk_path(r, text, positive, site, predicates=True) for positive in (False, True)]
            record.update(paths=paths, fixed=fixed, calls=calls)
        record["seen"] = sorted(r.seen)
        routines.append(record)
    data = dict(image_sha256=sha(image.data), core_sha256=sha(raw), routines=routines)
    templates = [HERE.parent / "LengthWrite.lean.inc", HERE / "slot_paths/prefix_model.lean.inc"]
    return replay_stores(data, "prefixes", templates, "PrefixSlots", direct, out)


def bulk_path(r, text, positive, site, *, predicates=False):
    """Expose Makoto's lifted guards to both slot proofs and changed-instruction controls."""
    raw = struct.pack(f"<{len(r.words)}I", *r.words)
    source, (decls, goals, seen) = json.loads(run_checker(
        "release/copy_paths", ["bulk"], [encoded([text, positive, site]), raw]))
    r.seen.update(seen)
    return (decls, goals) if predicates else source


def memory_observations(image, core, out):
    """Run the separate source, copy, overlap and finalizer observers on the linked bytes."""
    from native_suite import bind_buffers
    from native_suite import writer_proof
    from release import sha_stream_bounds, span_writer_result
    from native_suite import copy_proof

    entries = image.core_entries(core)
    ids = {f["name"]["module"]+"::"+f["name"]["name"]: i for i, f in enumerate(core["fns"])}
    imports, _ = linkage(image)
    bind_buffers("fields", core)
    span_writer_result.bind_prefix(core)
    span_writer_result.check_bulk(image, core, out / "bulk-prefix")
    rows = []
    for caller in ("payload::copy_bytes", "payload::finish_field", "payload::put_span", "sha2::clear_tail",
                   "sha2::finalize", "sha512::clear_tail", "sha512::finalize", "text::write"):
        base, code = entry = entries[ids[caller]]
        extra = None
        if caller.endswith("clear_tail"):
            extra = int(run_checker("padding_effects", ["shape"], [encoded(core["fns"][ids[caller]])]))
        elif caller.endswith("finalize"):
            compressor = entries[ids[caller.split("::")[0]+"::compress"]][0]
            width = 64 if caller.startswith("sha2") else 128
            extra = sha_stream_bounds.padding_calls(image, imports, entry, compressor, width)
        elif caller.endswith("finish_field"):
            r = Routine(*entry)
            writer_proof(field_lemmas(r, imports), out / "field-overlap")
            extra = sorted(r.seen)
        elif caller.endswith("copy_bytes"):
            target = out / "full-slice"
            target.mkdir(exist_ok=True)
            copy_proof(image, core, target, full_source=True)
            extra = [copy_trace(code, base, imports, positive, True)[2] for positive in (False, True)]
        rows.append((caller, base, code.hex(), extra))
    symbols = sorted((pc, name) for pc, name in imports.items() if name in ("_memmove", "_memcpy", "_bzero"))
    return encoded([symbols, rows])


def memory_domains(imagefile, corefile, out, previous=None):
    from core_binding import release_lean as lean

    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    image = Image(imagefile)
    raw = corefile.read_bytes()
    observations = memory_observations(image, json.loads(raw), out)
    inputs = [observations, (HERE / "memory_domains.lean.inc").read_bytes()]
    source = run_checker("release/copy_paths", ["memory"], inputs)
    lean(out, "MemoryDomains", source.decode())
    modules = ("MemoryDomains.lean", "field-overlap/LengthWriteCandidate.lean",
               "bulk-prefix/LengthWriteCandidate.lean", "full-slice/CopyCandidate.lean")
    files = [out / name for name in modules]
    if previous is not None:
        files.extend([previous, *(previous.parent / name for name in modules)])
    report = json.loads(run_checker("release/copy_paths", ["memory-report"], [*inputs, image.data, raw],
                                    trailing=files))
    write_json(out / "memory-domains.json", report)
    return report


# Keep the independent instruction and Core observer here. The slot_claims
# package owns the leaf inventory, path budgets, Lean text and receipts.
SLOT_MODELS = HERE / "slot_claims"
SLOT_TEMPLATES = [SLOT_MODELS / (name + ".lean.inc") for name in ("Access", "Bounds", "Spill", "Physical")]


def scalar_claims(mode, *inputs, trailing=()):
    return run_checker("release/slot_claims", [mode], inputs, trailing=trailing)


@lru_cache(maxsize=1)
def scalar_catalog():
    return json.loads(scalar_claims("--catalog"))


def scalar_entries(image, core, names=None):
    if names is None:
        names = set(scalar_catalog()["leaves"])
    entries = []
    for fid, (pc, body) in image.core_entries(core).items():
        key = core["fns"][fid]["name"]
        name = key["module"] + "::" + key["name"]
        if name in names:
            entries.append((name, fid, pc, body))
    require({entry[0] for entry in entries} == names and len(entries) == len(names),
            "missing or duplicate scalar entries")
    return entries


def scalar_trace(image, core, fid, pc, body, *, stores=False):
    from core_expr import boolean, typename
    from core_verify import contract_domain, equivalence, inputs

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
        data.update(fid=fid, start=pc, roots=[domain.name, coverage.name],
                    events=list(accesses), visits=sorted(visits), returns=len(returns),
                    indirect=[pc + 4*i for i, w in enumerate(words(body)) if proposed_kind(w) == "indirect"])
    else:
        data.update(pc=pc, domain=domain.name, returns=[(n, guard.name) for n, guard in returns])
    data["lines"] = [[v.name, typename(v.width), rhs] for v, rhs in terms.lines]
    return data


def scalar_obligation(image, core, fid, pc, body, bound=None, witness=None, *, leaf=None):
    from core_verify import linked_callees
    data = scalar_trace(image, core, fid, pc, body)
    data.update(bound=bound, witness=witness,
                callees=list(linked_callees(core, leaf, body, pc, image)) if leaf else None)
    return json.loads(scalar_claims("--finish", encoded(data), body))


def lift_scalar(image, core, entry):
    name, fid, pc, body = entry
    return scalar_obligation(image, core, fid, pc, body, leaf=name)


def scalar_receipt(kind, path, image, entries, raw=b"", **facts):
    packet = encoded(dict(kind=kind, entries=entries, **facts))
    report = json.loads(scalar_claims("--report", packet, image.data, raw))
    write_json(path, report)
    return report


def scalar_progress(image, core, out, replay=None):
    from core_binding import release_lean as lean
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)

    def prove(entry):
        source, row = lift_scalar(image, core, entry)
        folder = entry[0].replace("::", "-")
        lean(out/folder, "ScalarProgress", source, sat=True, previous=replay.resolve()/folder if replay else None)
        return entry[0], row

    with ThreadPoolExecutor(max_workers=3) as workers:
        rows = dict(workers.map(prove, scalar_entries(image, core)))
    return scalar_receipt("progress", out/"scalar-progress.json", image, rows)


def scalar_projection(image, core, entry):
    _, fid, pc, body = entry
    data = scalar_trace(image, core, fid, pc, body, stores=True)
    bounds, spill, physical, row = json.loads(scalar_claims("--scalar", encoded(data), body,
                                                            trailing=SLOT_TEMPLATES))
    row["machine_sha256"] = sha(body)
    return "SlotScalar" + str(fid), bounds, spill, physical, row


def scalar_control(image, core, out):
    _, fid, start, body = scalar_entries(image, core, {"payload::write_bool"})[0]
    offset, before, after = json.loads(scalar_claims("--mutate", body))
    changed = body[:offset] + int(after, 16).to_bytes(4, "little") + body[offset+4:]
    data = dict(pc=start+offset, original=scalar_trace(image, core, fid, start, body, stores=True),
                changed=scalar_trace(image, core, fid, start, changed, stores=True))
    source = scalar_claims("--control", encoded(data), body, trailing=SLOT_TEMPLATES[:1])
    proof = compile_module(out, "ScalarStoreMutation", source.decode(), [out])
    return dict(pc=start+offset, original=before, mutated=after, proof_sha256=proof)


def scalar_slots(image, corepath, out, names=None):
    from core_binding import verify_frame
    out = out.resolve()
    raw = corepath.read_bytes()
    core = json.loads(raw)

    def prove(entry):
        name = entry[0]
        part = out/name.replace("::", "-")
        ns, bounds, spill, _, row = scalar_projection(image, core, entry)
        verify_frame(part, ns+"Proof", ns+".checked", bounds, namespace_audit=True)
        row.update(saved_bytes_sha256=compile_module(part, ns+"Spill", spill, [part]),
                   source_sha256=sha((part/(ns+"Proof.lean")).read_bytes()),
                   lrat_sha256=sha((part/"refutation.lrat").read_bytes()))
        return name, row

    entries = scalar_entries(image, core, names or set(scalar_catalog()["writers"]))
    with ThreadPoolExecutor(max_workers=2) as workers:
        rows = dict(workers.map(prove, entries))
    return scalar_receipt("slots", out/"link-slot-scalars.json", image, rows, raw,
                          control=scalar_control(image, core, out))


def physical_scalars(image, core, scalar, models):
    out = scalar.resolve()
    paths = [out, models.resolve()]
    memory = compile_module(out, "StoreEffects", (HERE/"store_effects.lean.inc").read_text(), paths)
    common = compile_module(out, "SlotScalarStore", (HERE/"slot_scalar_store.lean.inc").read_text(), paths)
    raw = (out/"link-slot-scalars.json").read_bytes()
    baseline = json.loads(raw)
    require(baseline["image_sha256"] == sha(image.data), "different scalar proof image")
    done = {}
    for entry in scalar_entries(image, core, set(baseline["entries"])):
        name = entry[0]
        part = out/name.replace("::", "-")
        ns, _, _, physical, row = scalar_projection(image, core, entry)
        scalar_claims("--rebind", encoded(dict(observed=row, saved=baseline["entries"][name])),
                      trailing=[part/(ns+"Proof.lean"), part/(ns+"Spill.lean")])
        done[name] = compile_module(part, ns+"Native", physical, [part, *paths])
    return scalar_receipt("physical", out/"physical-scalar-stores.json", image, done, raw, model=memory, common=common)


if __name__ == '__main__' and sys.argv[1:2] == ['--scalar-observations']:
    # Temporary bridge to the symbolic Core interpreter. The Makoto checker
    # reconstructs the machine ranges and the whole bounded-path obligation.
    from core_verify import linked_callees
    imagefile, corefile, catalog, folder = map(Path, sys.argv[2:])
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    names = set(json.loads(catalog.read_bytes())["leaves"])
    for name, fid, pc, body in scalar_entries(image, core, names):
        trace = scalar_trace(image, core, fid, pc, body)
        trace.update(bound=None, witness=None, callees=list(linked_callees(core, name, body, pc, image)))
        (folder / str(fid)).write_bytes(encoded(trace))
    sys.exit(0)


if __name__ == '__main__' and sys.argv[1:2] == ['--scalar-progress']:
    parser = argparse.ArgumentParser(prog="scalar_progress.sh",
        description="Prove bounded completion and store ranges of scalar codec paths under their source contracts.")
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--slots", action="store_true", help="prove scalar stores and saved-byte preservation")
    parser.add_argument("--only", action="append", help="repeatable writer filter for --slots")
    parser.add_argument("--physical", type=Path, metavar="DIRECT", help="verify with the direct-stack proof archive")
    args = parser.parse_args(sys.argv[2:])
    if args.slots:
        if args.replay:
            parser.error("--replay applies to scalar progress")
        if args.only and not set(args.only).issubset(scalar_catalog()["writers"]):
            parser.error("unknown scalar writer")
        image = Image(args.image)
        ans = scalar_slots(image, args.core, args.out, set(args.only or []))
        if args.physical:
            physical_scalars(image, json.loads(args.core.read_bytes()), args.out, args.physical)
        print("Checked", len(ans["entries"]), "scalar writers")
    else:
        if args.only or args.physical:
            parser.error("--only and --physical require --slots")
        ans = scalar_progress(Image(args.image), json.loads(args.core.read_bytes()), args.out, args.replay)
        print("Checked", len(ans["entries"]), "scalar progress bounds")
    sys.exit(0)


if __name__ == '__main__' and sys.argv[1:2] == ['--memory-domains']:
    parser = argparse.ArgumentParser(prog="memory_domains.sh", description="Check typed loans at Darwin memory calls.")
    for key in ("image", "core", "out"):
        parser.add_argument("--"+key, required=True, type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args(sys.argv[2:])
    report = memory_domains(args.image, args.core, args.out, args.replay)
    print("Verified memory import domains:", len(report["sites"]))
    sys.exit(0)


if __name__ == '__main__' and sys.argv[1:2] == ['--array-progress']:
    parser = argparse.ArgumentParser(prog='array_read_progress.sh',
                                     description='Replay progress for a linked array operation.')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true', help='check the array writer')
    mode.add_argument('--encoder', type=Path, metavar='PAYLOAD', help='check against a replayed --write directory')
    for name in ('image', 'core', 'out'):
        parser.add_argument('--' + name, required=True, type=Path)
    args = parser.parse_args(sys.argv[2:])
    result = array_progress(Image(args.image), json.loads(args.core.read_bytes()), args.out,
                            write=args.write, payload=args.encoder)
    print(result['theorem'])
    sys.exit(0)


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
