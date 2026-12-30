"""Check native normal-return values and memory effects against one linked Norito Core."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import check_containers, encoded, execution_bounds, run_checker
from core_verify import RELEASE_ENCODER, SELECTED
from core_binding import crc16 as check_crc16, crc64_replay as check_crc64
from macho import Image, inventory_packet, proof_inventory, require
from norito import sha, write_json
from native_suite import copy_proof, field_proof, proof_sources, text_object
from core_binding import crc_span as crc_wrapper
from utf8 import run as check_utf8, source_utf8


def compose(mode, data, *raw):
    return json.loads(run_checker("release/effect_groups", [mode], [encoded(data), *raw]))


def qualified(fn):
    name = fn["name"]
    return name["module"] + "::" + name["name"]


def check_scalar(imagefile, corefile, out, previous=None, log=None, *, selected=SELECTED):
    cmd = [sys.executable, HERE.parent/'core_verify.py', '--object', imagefile,
           '--core', corefile, '--output', out]
    for name in sorted(selected):
        cmd.extend(['--only', name])
    if previous is not None:
        cmd.extend(['--replay', previous])
    subprocess.run(cmd, check=True, stdout=log, stderr=subprocess.STDOUT if log else None)
    result = json.loads((out/'core-results.json').read_bytes())
    compose("selection", {"expected": sorted(selected), "actual": [r["name"] for r in result["entries"]]})
    return result


def check_encoder(imagefile, corefile, out, replay=None):
    return check_scalar(imagefile, corefile, out, replay, selected=RELEASE_ENCODER)


def native_group(image, stage, *, core=None):
    """Share the immutable input bytes and tools with the independent observers."""
    from core_binding import _tools

    with tempfile.TemporaryDirectory(prefix="effect-view-") as tmp:
        imagefile = Path(tmp) / "image"
        imagefile.write_bytes(image.data)
        tools = ["image", "release/effect_groups"]
        args = ["adapter", imagefile]
        if core is not None:
            program = Path(tmp) / "core"
            program.write_bytes(encoded(core))
            tools.extend(["core_tables", "compression", "padding_effects", "initial_effects",
                          "update_effects", "sha_wrappers"])
            args = ["sha", imagefile, program]
        cmd = ["sh", HERE / "normal_effects.sh", *args, stage]
        return json.loads(subprocess.check_output(cmd, env=_tools(*tools)))


def check_frames(image, core, out, *, imagefile, corefile, definitions):
    from core_binding import frame_replay
    from core_binding import linked_range, range_source
    from core_binding import header_replay

    rows = [frame_replay("header", image, core, out / "header"),
            *frame_replay("write", image, core, out / "write"),
            *frame_replay("read", image, core, out / "read"),
            *frame_replay("closed", image, core, out / "closed")]
    functions = list(map(qualified, core["fns"]))
    images = []
    if "frame::inspect_header_bounded" in functions:
        require(all((imagefile, corefile, definitions)), "streaming source bridge needs the exact release inputs")
        execution_bounds(image, core, out / "bounds")
        checked = header_replay("streaming", image, core, out / "bounded", out / "bounds")
        crc = linked_range(image, core, out / "range")
        bridge = range_source(imagefile, corefile, definitions, out / "range", out / "range-source")
        images = [r["image_sha256"] for r in (checked, crc, bridge)]
        rows.extend([
            {"name": "frame::inspect_header", "reachable_words": 2,
             "assumes": ["inspect_header_bounded"], "domain": checked["domain"]},
            {"name": "frame::inspect_header_bounded", "reachable_words": checked["reachable_header_words"],
             "assumes": ["read_word"], "domain": checked["domain"]},
            {"name": crc["name"], "reachable_words": len(image._function_bytes(crc["start"])) // 4,
             "assumes": [], "domain": crc["domain"], "theorem": bridge["theorem"]},
        ])
    deps = compose("frames", {"functions": functions, "images": images,
                              "rows": [{"name": r["name"], "assumes": r["assumes"]} for r in rows]})
    for row, patch in zip(rows, deps, strict=True):
        row.update(patch)
    return rows


def check_literals(image, core, out):
    import core_closed
    from core_binding import literal_replay
    from package_closed import PackageCalls, reject_bad_loans

    class WithCache(PackageCalls):
        helper_total = True

    operations = literal_replay("public", image, core, out / "public")
    helper = literal_replay("cache", image, core, out / "cache")
    names = [r["name"] for r in operations]
    fixtures = compose("fixtures", [qualified(f) for f in core["fns"] if f["test"]])
    closed = core_closed.run(image, core, out / "closed", set(names) | {"literal::prefix_crc"},
                             names=set(fixtures), call_model=WithCache)
    controls = reject_bad_loans(image, core, literals_only=True)
    changes = compose("literals", {"operations": names, "fixtures": fixtures, "controls": controls,
                                   "closed": [[r["name"], bool(r["excluded_paths"])] for r in closed]})
    rows = [*operations, *closed]
    for row, patch in zip(rows, changes, strict=True):
        if patch.get("cache_helper_total"):
            row["cache_helper"] = helper
        row.update(patch)
    return rows


def check_fixtures(image, core, out, available):
    import core_closed, package_closed

    names = compose("units", sorted(core_closed.CASES | package_closed.NAMES))
    rows = core_closed.run(image, core, out / "units", available, names=set(names), call_model=package_closed.PackageCalls)
    return [*rows, package_closed.text_fixture(image, core, out, available, release=True)]


def check_text_entries(image, core, stage):
    source = stage / "utf8-source"
    source.mkdir(parents=True, exist_ok=True)
    source_utf8(core, source)
    utf8 = check_utf8(image, core, release=True)
    copies = []
    for full_source in (False, True):
        destination = stage / ("payload-copy" if full_source else "text-copy")
        destination.mkdir()
        copies.append(copy_proof(image, core, destination, full_source=full_source))
    objects = text_object(image, core, stage / "text-object", release=True)
    return compose("text", dict(utf8=utf8, copies=copies, object=objects))


def generated_routines(image, core, crc, a2, literal_rows):
    observations = dict(crc=crc, entries=a2["entries"], literals=literal_rows, symbols=image.text_symbols())
    return compose("generated", observations, inventory_packet(image, core, {}), image.data)


def leaf_producers(image, core, stage, imagefile, corefile, definitions):
    return {
        'crc16': lambda: compose("crc16", check_crc16(image, core, release=True)),
        'text': lambda: check_text_entries(image, core, stage),
        'sha': lambda: native_group(image, stage, core=core),
        'frames': lambda: check_frames(image, core, stage/'frames', imagefile=imagefile,
                                     corefile=corefile, definitions=definitions),
        'literals': lambda: check_literals(image, core, stage/'literals'),
        'fields': lambda: field_proof(imagefile, corefile, stage/'fields', 'effects'),
    }


def dependent_groups(image, core, stage, groups, replay_domains=None):
    available = {row['name'] for rows in groups.values() for row in rows}
    groups['containers'] = check_containers(image, core, stage/'containers', available, replay_domains)
    available.update(row['name'] for row in groups['containers'])
    groups['closed'] = check_fixtures(image, core, stage/'closed', available)
    return groups


def ordered(groups, *, replay=False):
    keys = compose("replay-families" if replay else "families", list(groups))
    return {family: groups[family] for family in keys}


def index(imagefile, corefile, stage, groups, *, compare=None):
    image = Image(imagefile)
    source = corefile.read_bytes()
    core = json.loads(source)
    groups = ordered(groups)
    evidence, callees = proof_inventory(image, core, groups)
    unit = native_group(image, stage / "adapter")
    helper = json.loads((stage / "crc64/helper.json").read_bytes())
    generated = generated_routines(image, core, helper, {"entries": [unit["symbol"]]}, groups["literals"])
    request = dict(groups=groups, generated=generated, adapter=unit, helper=helper)
    if compare:
        request["previous"] = json.loads(compare.read_bytes())

    # Hash the exact files that will be published. Keep rejected evidence
    # private even if a helper contract or a replay identity fails late.
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        records = {"entry-proofs.json": evidence, "linked-callees.json": callees,
                   "verification-sources.json": proof_sources("release")}
        for name, value in records.items():
            write_json(Path(tmp) / name, value)
        report = compose("index", request, image.data, source,
                         *((Path(tmp) / name).read_bytes() for name in records))
        for name in records:
            (Path(tmp) / name).replace(stage / name)
    write_json(stage / "normal-effects.json", report)
    return report


def index_witnesses(archive, destination):
    """Index advisory LRAT witnesses by the exact DIMACS bytes emitted by Lean."""
    destination.mkdir(parents=True,exist_ok=True)
    pairs = [[str(cnf.resolve()), str(cnf.parent.resolve())]
             for cnf in sorted(archive.rglob("problem.cnf"))
             if (cnf.parent / "refutation.lrat").is_file()]
    for key, directory in compose("witnesses", pairs).items():
        entry = destination / key
        if not entry.exists():
            entry.symlink_to(directory, target_is_directory=True)


@contextmanager
def witnesses_from(archive):
    if not archive:
        yield
        return
    key = 'MAKOTO_CORE_WITNESS_INDEX'
    previous = os.environ.get(key)
    with tempfile.TemporaryDirectory(prefix='norito-effect-witnesses-') as tmp:
        index_witnesses(archive,Path(tmp))
        os.environ[key] = tmp
        try:
            yield
        finally:
            if previous is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = previous


def proof_directory(reportfile, report):
    leaf = run_checker("release/string_evidence", ["directory"], [encoded(report)]).decode()
    return reportfile.resolve().parent / leaf


def compare_replay(image, corefile, reportfile, groups):
    """Compare all regenerated native rows after the source-bound qualifier checked their proofs."""
    receipt = reportfile.read_bytes()
    folder = proof_directory(reportfile, json.loads(receipt))
    source = corefile.read_bytes()
    checked = proof_inventory(image, json.loads(source), ordered(groups, replay=True))
    return json.loads(run_checker("release/effect_groups", ["replay"], [
        receipt, image.data, source, (folder / "entry-proofs.json").read_bytes(),
        (folder / "linked-callees.json").read_bytes(), encoded(checked)]))


def run(imagefile, corefile, definitions, stage, previous=None):
    imagefile,corefile,definitions,stage = (p.resolve() for p in (imagefile,corefile,definitions,stage))
    stage.mkdir(parents=True,exist_ok=True)
    rules = proof_sources("release")
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    source, linked = sha(corefile.read_bytes()), sha(image.data)
    replay = proof_directory(previous,json.loads(previous.read_bytes())) if previous else None
    producers = leaf_producers(image,core,stage,imagefile,corefile,definitions)
    producers.update(core=lambda:check_scalar(imagefile,corefile,stage/'core',replay/'core/core-results.json' if replay else None)['entries'],
                     encoder=lambda:check_encoder(imagefile,corefile,stage/'encoder',replay/'encoder/core-results.json' if replay else None)['entries'])
    def crc():
        out = stage/'crc64'
        h = check_crc64(imagefile,'_mk_crc64_xz_copy',True,out/'helper')
        write_json(out/'helper.json',h)
        return [crc_wrapper(image,core,h,out/'wrapper')]
    producers['crc64'] = crc
    for key in producers:
        (stage/key).mkdir(parents=True,exist_ok=True)
    def check(name):
        return name,producers[name]()
    with ThreadPoolExecutor(max_workers=3) as pool:
        groups = dict(pool.map(check, producers))
    dependent_groups(image,core,stage,groups,replay/'containers/reader-domains/domains.json' if replay else None)
    for key,rows in groups.items():
        write_json(stage/key/'entries.json',dict(checker=key,entries=rows,core_sha256=source,image_sha256=linked))
    require(sha(imagefile.read_bytes()) == linked and sha(corefile.read_bytes()) == source,'native inputs changed')
    require(rules == proof_sources("release"), 'proof rules changed during native effect verification')
    return index(imagefile,corefile,stage,groups,compare=previous)


def release_observers(work, previous, scalar_replay, encoder_replay):
    """Run the remaining effect and mutation observers for the native release driver."""
    from saniwa.verify import SPAN_DOMAIN, counterexamples, span_controls

    stage = work / "proofs"
    imagefile, corefile = stage / "build/library.dylib", stage / "build/library.core.json"
    artifact, ofuda = stage / "source/norito.core", stage / "source/norito.ofuda"
    archive = proof_directory(previous, json.loads(previous.read_bytes())) if previous else None
    image, core = Image(imagefile), json.loads(corefile.read_bytes())
    def read(name):
        return json.loads((work / (name + ".json")).read_bytes())

    with witnesses_from(archive):
        if archive:
            scalar_replay = scalar_replay or archive / "core/core-results.json"
            encoder_replay = encoder_replay or archive / "encoder/core-results.json"
        with (stage / "scalar.log").open("wb") as log:
            scalar = check_scalar(imagefile, corefile, stage / "scalar", scalar_replay, log)
        encoder = check_encoder(imagefile, corefile, stage / "encoder", encoder_replay)
        helper = check_crc64(imagefile, "_mk_crc64_xz_copy", True)
        wrapper = crc_wrapper(image, core, helper, stage / "crc64-wrapper")
        progress = execution_bounds(image, core, stage / "progress", mode="widths")
        def changes(family, folder):
            return counterexamples(family, imagefile, artifact, stage / (folder + "-mutations"))

        guard = changes("guards", "guard")
        controls = {"scalar_entries": changes("entry", "entry"), "widths_and_loops": changes("widths", "width"),
                    "tails": changes("tails", "tail"), "padding": changes("padding", "padding")}
        controls["spans"] = span_controls(imagefile, artifact, ofuda, stage / "saniwa-spans/native.a2.json",
                                          read("spans"), stage / "span-mutations")
        groups = {"core": scalar["entries"], "encoder": encoder["entries"],
                  "saniwa-a2": read("portable"), "crc64": [wrapper]}
        for name, produce in leaf_producers(image, core, stage, imagefile, corefile, stage / "PackageDefs.lean").items():
            groups[name] = produce()
        dependent_groups(image, core, stage, groups, archive / "containers/reader-domains/domains.json" if archive else None)
        if previous:
            compare_replay(image, corefile, previous, groups)
        evidence, callees = proof_inventory(image, core, groups)
        generated = generated_routines(image, core, helper, read("scalar"), groups["literals"])
        write_json(stage / "entry-proofs.json", evidence)
        write_json(stage / "linked-callees.json", callees)
        for name, value in (("generated", generated), ("helper", helper), ("wrapper", wrapper), ("progress", progress),
                            ("guard-changes", guard), ("mutations", controls), ("span-domain", SPAN_DOMAIN), ("selected", sorted(SELECTED))):
            write_json(work / (name + ".json"), value)


if __name__ == "__main__" and sys.argv[1:2] == ["--release-observers"]:
    cli = argparse.ArgumentParser(description=release_observers.__doc__)
    cli.add_argument("--release-observers", type=Path, required=True)
    for flag in ("--replay", "--replay-scalar", "--replay-encoder"):
        cli.add_argument(flag, type=Path)
    args = cli.parse_args()
    release_observers(args.release_observers, args.replay, args.replay_scalar, args.replay_encoder)
    sys.exit(0)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','definitions','out'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--witnesses',type=Path,help='reuse matching LRAT refutations from a previous proof tree')
    cli.add_argument('--replay',type=Path,help='recheck retained scalar/encoder and reader proofs and compare all entry rows')
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'proofs'
        archive = args.witnesses
        if not archive and args.replay:
            archive = proof_directory(args.replay,json.loads(args.replay.read_bytes()))
        with witnesses_from(archive):
            report = run(args.image,args.core,args.definitions,stage,args.replay)
        archive = Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        write_json(out/'normal-effects.json',dict(report,proof_directory=archive.name))
    print(f'Checked native return and effect obligations for {report["core_entries"]} Core entries.')
