"""Produce or replay source-bound Saniwa A2 evidence for linked Norito entries."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import require
from norito import PACKAGE, ROOT, digest, parse_source_verification, sha, snapshot_source


HERE = Path(__file__).resolve().parent
CONTROL_FAMILIES = ("guards", "entry", "widths", "tails", "padding", "crc-step")


def scalar_observations(family, image, core, entries):
    """Keep the independent symbolic interpreters as the source of terms."""
    from core_verify import KERNEL, equivalence

    profile = json.loads((HERE / "entries.json").read_bytes())
    required = set(profile[family])
    leaves, rotations, rows = [], {}, []
    if family == "scalar":
        required.update(KERNEL)
        leaves, rotations = profile["leaves"], profile["rotations"]
        name = "_norito_generated_main"
        pc, code = image.symbol(name)
        rows.append(dict(name=name, address=pc, bytes=len(code), closed=True,
                         offset=image.text.offset + pc - image.text.addr, export=image.export_address(name)))
    for fid, (pc, code) in entries.items():
        f = core["fns"][fid]
        name = f["name"]["module"] + "::" + f["name"]["name"]
        closed = not any(f[k] for k in ("params", "effects", "requires")) and f["ret"] == "Unit"
        row = dict(name=name, address=pc, offset=image.text.offset + pc - image.text.addr,
                   bytes=len(code), closed=closed)
        if name == "main::main":
            row.update(entry=fid == core["entry"], body=[s["kind"] for s in f["body"]])
        if name in required or (name in rotations and len(code) == 8):
            terms, claim, _ = equivalence(core, fid, code, pc, image)
            row["terms"] = dict(vars=len(terms.vars), memories=int(terms.memory) + len(terms.extra_memories),
                                args=terms.binders(), claim=terms.proposition(claim))
        rows.append(row)
    return dict(entries=rows, required=sorted(required), leaves=leaves, rotations=rotations)


def span_observations(family, image, core, entries):
    """Execute every layout and caller state, retaining the actual Core forwarding statements."""
    from core_binding import binding_digest
    from flow import linkage
    from release.encoder_span_result import NAMES, rows, source_call
    from release.span_writer_result import lift
    from span_calls import bind

    ids = bind(core)
    advance = core["fns"][ids["encoder", "advance"]]
    state, = (f for f in core["spec_fns"] if f["name"] == {"module": "encoder", "name": "write_state"})
    update = binding_digest(core, [advance, state], source_locations=False)
    target = ids["payload", "put_span"]
    pc, body = entries[target]
    if family != "spans":
        imports, _ = linkage(image)
        lift(pc, body, imports)
    observed = {}
    for name in NAMES:
        entry = entries[ids["encoder", name]]
        wrapper = core["fns"][ids["payload", name]]
        observed[name.removeprefix("write_")] = dict(
            address=entry[0], length=source_call(core, ids, name),
            wrapper=[stmt["kind"] for stmt in wrapper["body"]], rows=rows(name, entry, pc))
    return dict(entries=observed, target=target, update=update)


def guard_observations(image, core, entries):
    """Supply the independently lifted stack locations and actual instruction words."""
    from flow import annotate, linkage, words
    from release.guards import expected_guarded_entries, guard_site

    starts = set(image.starts)
    imports, probes = linkage(image)
    terminal, = (p for p, name in imports.items() if name == "___stack_chk_fail")
    slot, = (p for p, binding in image.bind_names.items() if binding == ("___stack_chk_guard", 1, 0))
    names = {pc: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
             for i, (pc, _) in entries.items()}
    rows = []
    for start in image.starts:
        code = words(image._function_bytes(start))
        depths, _ = annotate(start, code, starts, imports, probes)
        guard = guard_site(image, start, code, depths, terminal, slot)
        if guard is not None:
            pc = guard["checkAt"]
            call, = words(image.read(guard["failure"], 4))
            rows.append(dict(name=names[start], pc=pc, words=words(image.read(pc, 24)), call=call,
                             failure=guard["failure"], spill=guard["fp_offset"] % 2**64))
    return dict(required=sorted(expected_guarded_entries(set(names.values()))), terminal=terminal,
                slot=slot, entries=rows)


def observe_padding(image, core, entries):
    """Supply raw words and independent Core effects, including every suffix start."""
    from flow import linkage, words
    from sha_padding import core_effect, shape
    imports, _ = linkage(image)
    bzero, = (addr for addr, symbol in imports.items() if symbol == "_bzero")
    rows = []
    for fid, (pc, raw) in entries.items():
        fn = core["fns"][fid]
        module, name = (fn["name"][k] for k in ("module", "name"))
        if module not in ("sha2", "sha512") or name not in ("clear_tail", "write_length"):
            continue
        size = shape(fn)
        params = len(fn["params"]) - 1
        initial = list(range(1, size + 1))
        if name == "clear_tail":
            effects = [core_effect(fn, initial, [start]) for start in range(size + 1)]
        else:
            lanes = [tuple(size + 1 + 8 * k + j for j in range(8)) for k in range(params)]
            effects = core_effect(fn, initial, lanes)
        rows.append(dict(module=module, name=name, pc=pc, code=words(raw), size=size,
                         params=params, requires=fn["requires"], effects=effects))
    return dict(bzero=bzero, rows=rows)


def loop_goals(imagefile, corefile):
    from core_binding import encoded, run_checker
    from macho import Image
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    rows = []
    for fid, (pc, _) in image.core_entries(core).items():
        name = core["fns"][fid]["name"]
        rows.append([name["module"] + "::" + name["name"], pc, *image._ranges[pc]])
    template = Path(__file__).with_name("length_loop_claim.lean.inc")
    return json.loads(run_checker("length_loops", [], [image.data, encoded(rows), template.read_bytes()]))


def tail_abi_checks(image, core, fid, invoke):
    """Check the unsupported shapes against the production tail decoder."""
    from copy import deepcopy
    from core_binding import encoded, run_checker

    rejected = []
    for side in ("wrapper", "callee", "enum"):
        altered = deepcopy(core)
        fn = altered["fns"][fid]
        if side == "enum":
            values = altered["types"][fn["locals"][3]["ty"]["Enum"]]["Enum"]["variants"]
        else:
            callee = fn["body"][-2]["kind"]["Call"]["callee"]["Fn"]
            values = (fn if side == "wrapper" else altered["fns"][callee])["params"]
        values[:] = json.loads(invoke("abi", dict(side=side, values=values)))
        try:
            rows = [[i, pc, *image._ranges[pc]] for i, (pc, _) in image.core_entries(altered).items()]
            run_checker("tail_goals", [], [image.data, encoded(altered), encoded(rows)])
        except ValueError as exc:
            expected = "unsupported tail argument type" if side == "enum" else "stack-passed arguments"
            require(expected in str(exc), "unexpected tail ABI rejection")
            rejected.append(dict(input=side, rejection=str(exc)))
        else:
            raise ValueError("accepted unsupported tail ABI " + side)
    return rejected


def counterexamples(family, imagefile, corefile, out):
    """Feed actual changed images back through the independent interpreters and Lean."""
    from core_binding import encoded, run_checker
    from core_verify import equivalence
    from flow import linkage
    from macho import Image
    from norito import write_json
    from release.acyclic_progress import compile_module

    require(family in CONTROL_FAMILIES, "unknown counterexample family")
    table = (HERE / "counterexamples" / (family + ".json")).read_bytes()
    spec = json.loads(table)
    require(spec["family"] == family, "wrong counterexample table")

    def invoke(mode, observations, *inputs):
        try:
            return run_checker("saniwa/counterexamples", [mode], [table, encoded(observations), *inputs])
        except ValueError as exc:
            case = spec["cases"][observations["case"]][0] if mode in ("patch", "source") else mode
            raise ValueError(f"{family} {case} failed ({exc})") from exc

    out.mkdir(parents=True, exist_ok=True)
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    entries = image.core_entries(core)
    ids = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): i for i in entries}
    context = dict(entries={k: [entries[i][0], *image._ranges[entries[i][0]]] for k, i in ids.items()})
    result = dict(image_sha256=sha(image.data))
    if family in ("tails", "entry", "crc-step"):
        result["core_sha256"] = sha(corefile.read_bytes())
    if family == "padding":
        context["memcpy"], = (pc for pc, sym in linkage(image)[0].items() if sym == "_memcpy")
    if family == "widths":
        loop = "encoder::write_length/length-loop-1"
        context["loop"] = loop_goals(imagefile, corefile)[loop]["address"]
    if family == "guards":
        guards = portable_goals("guard-controls", imagefile, corefile)
        require([row[0] for row in spec["cases"]] == list(guards), "changed guard inventory")

    receipts, claims, crc = [], [], {}
    for n, (label, name, _, kind, *args) in enumerate(spec["cases"]):
        if kind == "guard":
            claims.append([guards[label]])
            continue
        file, source = imagefile, corefile
        fid = ids[name]
        if kind == "source":
            body = core["fns"][fid]["body"]
            if family == "tails":
                result["rejected_abi_shapes"] = tail_abi_checks(image, core, fid, invoke)
                field, key = body[0]["kind"]["Let"]["rv"]["Variant"], "index"
            else:
                field, key = body[-1]["kind"]["Return"]["value"], "Copy"
                require(list(field) == [key], "different source return")
            field[key] = json.loads(invoke("source", dict(case=n, observed=field[key])))
            if family == "tails":
                source = out / "count-layout.core.json"
                source.write_text(json.dumps(core))
                result["changed_core_sha256"] = sha(source.read_bytes())
            else:
                source = out / "changed.core.json"
                write_json(source, core)
        else:
            record, data = invoke("patch", dict(context, case=n), image.data).split(b"\n", 1)
            edit = json.loads(record)
            file = out / (label + ".dylib")
            file.write_bytes(data)
            pc, before, after = edit["pc"], edit["original"], edit["replacement"]
            if family == "tails":
                receipts.append(dict(property=label, name=name, pc=pc, old=edit["before"],
                                     new=edit["after"], image_sha256=sha(data)))
            elif family == "padding":
                receipts.append(dict(label=label, name=name, pc=pc, original=before, changed=after,
                                     observed_byte=args[2], start=args[3], image_sha256=sha(data)))
            elif family in ("entry", "widths"):
                receipts.append(dict(label=label, address=pc, original=before, replacement=after,
                                     image_sha256=sha(data)))
                if family == "entry":
                    receipts[-1]["entry"] = name

        if family == "entry":
            changed = Image(file)
            pc, raw = changed.core_entries(core)[fid]
            terms, claim, _ = equivalence(core, fid, raw, pc, changed)
            require(not terms.extra_memories, "unexpected native ABI")
            claims.append([f"∀ {terms.binders()},\n  {terms.proposition(claim)}", 0, 0,
                           list(terms.vars), bool(terms.memory)])
        elif family == "widths" and name == "encoder::write_length":
            claims.append([loop_goals(file, source)[loop]["proposition"], edit["before"], edit["register"]])
        else:
            claims.append([portable_goals(family, file, source)[name]["proposition"]])
        if family == "crc-step":
            crc[label] = dict(image_sha256=sha(file.read_bytes()), core_sha256=sha(source.read_bytes()))

    text = invoke("render", claims).decode()
    result["proof_sha256"] = compile_module(out.resolve(), spec["module"], text, [out.resolve()])
    if family == "guards":
        return sorted(guards)
    if family == "crc-step":
        result.update(counterexamples=crc, previous=0, byte=0)
    else:
        result["native_mutations" if family == "tails" else "counterexamples"] = receipts
    write_json(out / spec["report"], result)
    return result


def portable_goals(family, imagefile, corefile):
    from core_binding import encoded, run_checker
    from macho import Image

    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    entries = image.core_entries(core)
    if family == "padding":
        return json.loads(run_checker("padding_goals", [], [encoded(observe_padding(image, core, entries))]))
    if family == "tails":
        rows = [[fid, pc, *image._ranges[pc]] for fid, (pc, _) in entries.items()]
        return json.loads(run_checker("tail_goals", [], [image.data, encoded(core), encoded(rows)]))
    if family in ("guards", "guard-controls"):
        observations = guard_observations(image, core, entries)
        files = ["guard_proposition"]
    elif family in ("scalar", "widths", "crc-step"):
        observations = scalar_observations(family, image, core, entries)
        files = ["equivalent"]
    elif family in ("spans", "span-transfer", "bridge"):
        observations = span_observations(family, image, core, entries)
        files = ["span_decision"] if family == "spans" else ["span_claim", "span_native", "span_source"]
        if family == "bridge":
            files += ["span_theorem", "span_transfer", "span_transfer_bridge"]
    else:
        raise ValueError("unknown portable goal family")
    templates = {}
    for key in files:
        text = (HERE / (key + ".lean.inc")).read_text()
        templates[key] = text if key in ("span_theorem", "span_transfer_bridge") else text.rstrip()
    data = encoded(dict(family=family, templates=templates, **observations))
    result = run_checker("portable_goals", [], [data])
    return result.decode() if family == "bridge" else json.loads(result)


def native_evidence(image, core, ofuda, work, previous=None, *, guards=False, widths=False, loops=False, padding=False, tails=False, spans=False, span_transfer=False, crc_step=False):
    """Use only after the matching capability-free source certificate has passed replay."""
    families = [label for enabled, label in ((guards, "-guards"), (widths, "-widths"), (loops, "-loops"), (padding, "-padding"), (tails, "-tails"), (spans, "-spans"), (span_transfer, "-span-transfer"), (crc_step, "-crc-step")) if enabled]
    require(len(families) <= 1, "choose one Saniwa evidence family")
    mode = ("replay" if previous is not None else "produce") + "".join(families)
    work.mkdir()
    bundle = work / "native.a2.json"
    if previous is not None:
        shutil.copyfile(previous, bundle)
    with tempfile.TemporaryDirectory(dir=work) as base, (work / "saniwa.log").open("wb") as log:
        result = subprocess.run(
            [
                "cargo",
                "run",
                "--release",
                "--locked",
                "-q",
                "-p",
                "saniwa",
                "--example",
                "norito_native",
                "--",
                mode,
                image,
                core,
                ofuda,
                base,
                bundle,
            ],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    if result.returncode:
        raise ValueError((work / "saniwa.log").read_text(errors="replace")[-4000:])
    data = json.loads(bundle.read_bytes())
    return bundle, {
        "image_sha256": data["image_sha256"],
        "core_sha256": data["core_sha256"],
        "source_certificate": data["source_certificate"],
        "entries": sorted(data["evidence"]),
        "bundle_sha256": sha(bundle.read_bytes()),
    }


SCALAR_CHECKS = "saniwa/scalar_checks"


def scalar_examples(image, core, work):
    """Lift each edited image independently and have Lean check the generated counterexamples."""
    from core_binding import encoded, run_checker
    from core_verify import FORMAL, equivalence
    from macho import Image

    rows = []
    for edit, data in image.controls("examples", image.entry_metadata(core), checker=SCALAR_CHECKS):
        candidate = work / (edit["label"] + ".dylib")
        candidate.write_bytes(data)
        changed = Image(candidate)
        fid = edit["id"]
        start, body = changed.core_entries(core)[fid]
        terms, claim, _ = equivalence(core, fid, body, start, changed)
        rows.append([edit["label"], terms.binders(), terms.proposition(claim)])
    source = work / "ScalarCounterexamples.lean"
    source.write_bytes(run_checker(SCALAR_CHECKS, ["render"], [encoded(rows)]))
    env = dict(os.environ, LEAN_PATH=str(work))
    subprocess.run(["lean", "-DwarningAsError=true", "-R", work, "-o", source.with_suffix(".olean"), source],
                   cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", source.stem], cwd=FORMAL, env=env, check=True)
    print(f"Rejected {len(rows)} native scalar code mutations", flush=True)


def scalar_controls(imagefile, core, ofuda, evidence):
    from core_binding import encoded, run_checker
    from macho import Image

    image = Image(imagefile)
    entry, words = image.symbol("_norito_generated_main")
    adapter = encoded([image.text.offset + entry - image.text.addr, len(words)])
    original = evidence.read_bytes()
    with tempfile.TemporaryDirectory(prefix="norito-a2-controls-") as scratch:
        work = Path(scratch)
        scalar_examples(image, json.loads(core.read_bytes()), work)
        candidate, bundle = work / "candidate.dylib", work / "input.json"
        for i in range(4):
            response = run_checker(SCALAR_CHECKS, ["envelope"], [adapter, image.data, original], trailing=[str(i)])
            header, data = response.split(b"\n", 1)
            label, expected = json.loads(header)
            candidate.write_bytes(data[:len(image.data)])
            previous = data[len(image.data):]
            if previous:
                bundle.write_bytes(previous)
            try:
                native_evidence(candidate, core, ofuda, work / label, bundle if previous else None)
            except ValueError as error:
                require(expected in str(error), f"{label}: unexpected rejection: {error}")
                print("Rejected", label, flush=True)
            else:
                raise ValueError("accepted " + label)


SPAN_DOMAIN = ('Separate typed writer and slice loans, valid layouts, private stack and an abstract returning '
                 'put_span. Each decoded caller forwards its original descriptors and cursor, preserves the '
                 'callee-save state, and returns the signed mode, cursor/failure/marker effects and unit result.')

SPAN_CHECKS = "saniwa/span_checks"


def _span_images(image, core, ids, mode):
    from release.encoder_span_result import NAMES

    entries = image.core_entries(core)
    table = {}
    for module, names in (("encoder", NAMES), ("payload", ("put_span", "put_prefix"))):
        for name in names:
            pc = entries[ids[module, name]][0]
            table[name] = [pc, *image._ranges[pc]]
    yield from image.controls(mode, table, checker=SPAN_CHECKS)


def exchanged_spans(image, core, ofuda, evidence, stage, *, transfer=False):
    """Ask the independent Saniwa reader to reject the two exchanged objects."""
    from core_binding import run_checker

    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        swapped = Path(tmp) / "swapped.json"
        swapped.write_bytes(run_checker(SPAN_CHECKS, ["exchange"], [evidence.read_bytes()]))
        try:
            native_evidence(image, core, ofuda, stage / "swapped", swapped,
                            spans=not transfer, span_transfer=transfer)
        except ValueError as exc:
            require("W0103" in str(exc) and "evidence goal differs" in str(exc),
                    "unrelated substitution refusal")
            return "W0103"
        raise ValueError("accepted exchanged caller objects")


def span_controls(imagefile, artifact, ofuda, bundle, replay, stage):
    """Replay changed goals with the ordinary lifter, Lean and Saniwa."""
    from core_binding import encoded, run_checker
    from flow import PIN
    from macho import Image
    from release.acyclic_progress import compile_module
    from release.encoder_span_result import rows
    from span_calls import bind

    image = Image(imagefile)
    core = json.loads(artifact.read_bytes())
    ids = bind(core)
    entries = image.core_entries(core)
    target = entries[ids["payload", "put_span"]][0]
    stage.mkdir(exist_ok=True)
    identities, changes, goals, observed = {}, {}, {}, []
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        candidate = Path(tmp) / "changed.dylib"
        for case, data in _span_images(image, core, ids, "callers"):
            name = case["name"]
            key = "encoder::" + name
            identities[key] = case["entry"]
            changes[key] = case["change"]
            observed.extend(rows(name, entries[ids["encoder", name]], target))
            candidate.write_bytes(data)
            goals[name] = portable_goals("spans", candidate, artifact)[key]["proposition"]
        proof = run_checker(SPAN_CHECKS, ["proof"], [encoded(goals)])
        check = compile_module(stage, "SpanCounterexamples", proof.decode(), [stage, PIN / ".lake/build/lib/lean"])

        changed = Path(tmp) / "changed.core"
        changed.write_bytes(run_checker(SPAN_CHECKS, ["source"], [json.dumps(core).encode()],
                                       trailing=[str(ids["encoder", "advance"])]))
        try:
            portable_goals("spans", imagefile, changed)
        except ValueError as exc:
            require("different signed cursor/failure/length update" in str(exc), "unrelated Core mutation refusal")
        else:
            raise ValueError("accepted a changed failed-writer update")
    require(sorted(replay["entries"]) == sorted(identities), "different replayed caller objects")
    swap = exchanged_spans(imagefile, artifact, ofuda, bundle, stage)
    return dict(entries=identities, observed_rows=observed, changed_native=changes, counterexamples_sha256=check,
                changed_source="encoder::advance failed flag store", swapped_object_control=swap)


def transfer_controls(imagefile, artifact, stage):
    from macho import Image
    from span_calls import bind
    from utf8 import VerificationError

    image = Image(imagefile)
    core = json.loads(artifact.read_bytes())
    controls = {}
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        candidate = Path(tmp) / "changed.dylib"
        for case, data in _span_images(image, core, bind(core), "transfer"):
            label, control = case["label"], case["change"]
            candidate.write_bytes(data)
            try:
                portable_goals("span-transfer", candidate, artifact)
            except (VerificationError, ValueError) as exc:
                require(control["diagnostic"] in str(exc), "unrelated refusal for " + label)
            else:
                raise ValueError("accepted changed " + label)
            controls[label] = control
    require(len(controls) == 3, "incomplete span transfer controls")
    return controls


def replay_spans(public_file, writer_file, evidence, out):
    """Recheck signed objects and pass the archive observations to Makoto."""
    from core_binding import encoded, run_checker
    from macho import Image
    from norito import write_json
    from release.composition_source import bind_source
    from release.string_results import archived

    public, public_dir = archived(public_file)
    writer, writer_dir = archived(writer_file)
    inputs = public_dir / "inputs"
    image, artifact, ofuda = (inputs / key for key in ("image", "artifact", "ofuda"))
    signed = bind_source(Image(image), (inputs / "core").read_bytes(), artifact.read_bytes(),
                         ofuda.read_bytes(), (inputs / "source-replay.jsonl").read_bytes())
    run_checker(SPAN_CHECKS, ["bind"], [
        encoded(dict(public=public, writer=writer, signed=signed)), public_file.read_bytes(),
        image.read_bytes(), (writer_dir / "EncoderSpan.lean").read_bytes(),
        (writer_dir / "EncoderSpan.olean").read_bytes(),
    ])
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="proofs-", dir=out.resolve()))
    bundle, replay = native_evidence(image, artifact, ofuda, stage / "replay", evidence, spans=True)
    observations = dict(signed=signed, writer=writer, replay=replay)
    run_checker(SPAN_CHECKS, ["replay"], [encoded(observations)])
    controls = span_controls(image, artifact, ofuda, bundle, replay, stage / "controls")
    observations.update(controls=controls, proof_directory=stage.name, domain=SPAN_DOMAIN)
    report = json.loads(run_checker(SPAN_CHECKS, ["receipt"], [encoded(observations), writer_file.read_bytes()]))
    write_json(stage / "portable-spans.json", report)
    write_json(out / "portable-spans.json", report)
    return report


def replay_transfers(args, stage):
    """Obtain fresh source, callee and bridge verdicts for the Makoto receipt."""
    from core_binding import check_archive, encoded, objects, run_checker
    from flow import PIN
    from macho import Image
    from norito import write_json
    from release.acyclic_progress import compile_module
    from release.span_writer_result import run as prove_callee
    from release.string_results import archived
    from span_calls import bind

    public, archive = archived(args.public)
    image, artifact, ofuda = (archive / "inputs" / key for key in ("image", "artifact", "ofuda"))
    require(artifact.read_bytes() == args.artifact.read_bytes() and ofuda.read_bytes() == args.ofuda.read_bytes(),
            "fresh source verification has different inputs")
    with (stage / "source-replay.log").open("wb") as log:
        subprocess.run([args.kamotsu, "--package", args.package, "verify", args.ofuda, args.artifact,
                        *args.review_flags], check=True, stdout=log, stderr=subprocess.STDOUT,
                       env=dict(os.environ, KAMOTSU_JOBS=os.environ.get("KAMOTSU_JOBS", "10")))
    directory = stage / "callee"
    directory.mkdir()
    callee = prove_callee(args.public, directory)
    receipt = directory / "span-writer.json"
    write_json(receipt, callee)
    core = json.loads(artifact.read_bytes())
    linked = Image(image)
    pc, code = linked.core_entries(core)[bind(core)["payload", "put_span"]]
    observations = dict(public=public, callee=callee, start=pc)
    run_checker(SPAN_CHECKS, ["callee"], [encoded(observations), linked.data, code])

    source = args.evidence
    if source is None:
        source, _ = native_evidence(image, artifact, ofuda, stage / "produce", span_transfer=True)
    bundle, replay = native_evidence(image, artifact, ofuda, stage / "independent-replay", source, span_transfer=True)
    observations["replay"] = replay
    run_checker(SPAN_CHECKS, ["objects"], [encoded(observations), artifact.read_bytes()])

    bridge = stage / "bridge"
    bridge.mkdir()
    paths = [bridge, directory, archive, archive / "full-word", PIN / ".lake/build/lib/lean",
             archive / "block", archive / "block/words"]
    check_archive(public, archive, paths)
    check_archive(callee, directory, paths)
    proof = compile_module(bridge, "SpanTransfer", portable_goals("bridge", image, artifact), paths)
    compiled = objects(bridge, paths)
    controls = transfer_controls(image, artifact, stage)
    swap = exchanged_spans(image, artifact, ofuda, bundle, stage, transfer=True)
    check_archive(public, archive, paths)
    check_archive(callee, directory, paths)
    observations.update(proof_directory=stage.name, compiled_modules=compiled, bridge_sha256=proof,
                        changed_image=controls, swapped_objects=swap)
    return json.loads(run_checker(SPAN_CHECKS, ["summary"], [
        encoded(observations), bundle.read_bytes(), args.public.read_bytes(), receipt.read_bytes(),
    ]))


def run(args):
    with tempfile.TemporaryDirectory(prefix="norito-saniwa-") as directory:
        work = Path(directory)
        image = work / "library.dylib"
        ofuda, core = snapshot_source(work / "source", args.ofuda, args.core)
        shutil.copyfile(args.image, image)
        core.write_bytes(core.read_bytes().removesuffix(b"\n"))
        cert = json.loads(ofuda.read_bytes())
        require(
            cert["package"]["name"] == "norito"
            and cert["package"]["kind"] == "lib"
            and cert["core"] == digest("core", core.read_bytes())
            and cert["summary"]["total"] == cert["summary"]["proved"]
            and not cert["assumptions"]
            and not any(cert["capabilities"].values()),
            "requires the matching proved, capability-free Norito source certificate",
        )
        # Fresh source replay authenticates the claimed source closure and totality.
        subprocess.run(
            [args.kamotsu.resolve(), "--package", args.package.resolve(), "verify", ofuda, core, *args.review_flags],
            cwd=ROOT,
            check=True,
            env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")),
        )
        bundle, result = native_evidence(
            image, core, ofuda, work / "native", args.evidence if args.mode == "replay" else None,
            guards=args.guards, widths=args.widths, loops=args.loops, padding=args.padding, tails=args.tails, spans=args.spans,
            crc_step=args.crc_step,
        )
        if args.mode == "produce":
            args.evidence.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=args.evidence.parent, delete=False) as tmp:
                path = Path(tmp.name)
                try:
                    with bundle.open("rb") as src:
                        shutil.copyfileobj(src, tmp)
                    tmp.close()
                    path.replace(args.evidence)
                finally:
                    path.unlink(missing_ok=True)
        print(f"Accepted {len(result['entries'])} native A2 objects for {result['source_certificate']}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--scalar-controls"]:
        parser = argparse.ArgumentParser(description="Check scalar counterexamples and native evidence refusals.")
        for key in ("image", "core", "ofuda", "evidence"):
            parser.add_argument("--" + key, type=Path, required=True)
        args = parser.parse_args(sys.argv[2:])
        scalar_controls(args.image.resolve(), args.core.resolve(), args.ofuda.resolve(), args.evidence.resolve())
        sys.exit(0)
    if sys.argv[1:2] == ["--span-transfer-replay"]:
        from norito import write_json

        parser = argparse.ArgumentParser(description="Replay the caller transfers with the checked span callee.")
        parser.add_argument("--span-transfer-replay", action="store_true", required=True)
        for key in ("public", "ofuda", "artifact", "out"):
            parser.add_argument(key, type=Path)
        for key in ("package", "kamotsu"):
            parser.add_argument("--" + key, type=Path, required=True)
        parser.add_argument("--evidence", type=Path, help="replay an archived pair of portable objects")
        args = parse_source_verification(parser)
        for key, value in vars(args).items():
            if isinstance(value, Path):
                setattr(args, key, value.resolve())
        args.out.mkdir(parents=True, exist_ok=True)
        stage = Path(tempfile.mkdtemp(prefix="proofs-", dir=args.out))
        report = replay_transfers(args, stage)
        write_json(stage / "span-transfer.json", report)
        write_json(args.out / "span-transfer.json", report)
        print("Accepted both span caller transfers with their signed callee heap, cursor and byte effects.")
        sys.exit(0)
    if sys.argv[1:2] == ["--span-replay"]:
        parser = argparse.ArgumentParser(prog=f"{sys.argv[0]} --span-replay",
                                         description="Replay the portable caller objects against the checked writer.")
        for key in ("public", "writer", "evidence", "out"):
            parser.add_argument(key, type=Path)
        args = parser.parse_args(sys.argv[2:])
        print(replay_spans(args.public, args.writer, args.evidence, args.out)["entries"])
        sys.exit(0)
    if sys.argv[1:2] == ["--controls"]:
        parser = argparse.ArgumentParser(prog=f"{sys.argv[0]} --controls",
                                         description="Generate and replay changed native and Core inputs.")
        parser.add_argument("family", choices=CONTROL_FAMILIES)
        for key in ("image", "core", "output"):
            parser.add_argument(key, type=Path)
        args = parser.parse_args(sys.argv[2:])
        report = counterexamples(args.family, args.image, args.core, args.output)
        print(report if isinstance(report, list) else json.dumps(report, indent=2))
        sys.exit(0)
    if len(sys.argv) == 5 and sys.argv[1] == "--emit":
        print(json.dumps(portable_goals(sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4]))))
        sys.exit(0)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["produce", "replay"])
    for key in ("image", "core", "ofuda", "evidence"):
        p.add_argument("--" + key, type=Path, required=True)
    families = p.add_mutually_exclusive_group()
    families.add_argument("--crc-step", action="store_true", help="check the signed streaming CRC byte update")
    families.add_argument("--spans", action="store_true", help="check the stateful field and byte writer callers")
    families.add_argument("--tails", action="store_true", help="prove linked tail-call arguments and destinations against Core")
    families.add_argument("--padding", action="store_true", help="prove the signed SHA padding helpers")
    families.add_argument("--widths", action="store_true", help="prove full release width and frame alignment entries")
    families.add_argument("--loops", action="store_true", help="prove the inlined release length-counter transitions and termination")
    families.add_argument("--guards", action="store_true", help="check the release epilogue and fatal branch propositions")
    p.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    p.add_argument("--package", type=Path, default=PACKAGE, help="source checkout whose Ofuda is replayed")
    run(parse_source_verification(p))
