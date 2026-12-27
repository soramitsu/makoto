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
    from release.encoder_span_rows import NAMES, rows, source_call
    from release.span_writer_rows import lift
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
