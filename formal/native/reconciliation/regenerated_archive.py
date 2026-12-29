#!/usr/bin/env python3
"""Check saved Sail and S1 bindings. Does not execute archived code or objects."""
import argparse
import hashlib
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import subprocess
import sys

if __package__:
    from . import regenerated_projection as projection, regenerated_replay as replay
else:
    import regenerated_projection as projection
    import regenerated_replay as replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
S1 = ROOT/"formal/lean/audit/S1"
pin, check, digest = projection.pin, projection.check, projection.digest
BASE = "92f958a03450a49cef492174f7e48eed487fd7d5a93d2eabdceb7096c4b4bbac"
BUILD = "d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f"
OLD = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
HANDLERS = ("8e56dc7970dbac28d5b95f0b08a67bd75ea00b60f1d4ec41148ce3cdc088c267",
            "6f3ab7ca30ba1cc9db7cbe7b197616924def25ee599e9e7d28c67def95c4a67e")
PROBES = ("92a63a656844c9c6e84f5c959fc28a272bf47bf12d850b0e3ec67eefba9e7ab5",
            "b37ea32fffef908a587a21ede59d6c4ff95cee9a53b90d23980e00d58991b7fb")


def verify_files(folder):
    rows = pin.read(folder/"SHA256SUMS", 2 << 20).decode().splitlines()
    expected = {}
    for row in rows:
        sha, name = row.split("  ",1)
        check(name not in expected and ".." not in Path(name).parts and not Path(name).is_absolute(),
              "bad manifest entry")
        expected[name] = sha
    files = {p.relative_to(folder).as_posix():p for p in folder.rglob("*") if p.is_file()}
    check(files.keys() == expected.keys() | {"SHA256SUMS"}, "unlisted or missing files")
    for name, sha in expected.items():
        check(not files[name].is_symlink(), "unexpected symlink")
        with files[name].open("rb") as stream:
            check(hashlib.file_digest(stream,"sha256").hexdigest() == sha, "changed "+name)
    sources = json.loads(pin.read(folder/"sources.json", 1 << 20))["source_files"]
    for name, value in sources.items():
        check(not Path(name).is_absolute() and ".." not in Path(name).parts, "bad source path")
        pin.read(ROOT/name, 32 << 20, value)
    print("Matched",len(rows),"files and",len(sources),"source hashes.",flush=True)


def generation(folder):
    source = json.loads(pin.read(folder/"inputs.json", 1 << 20, BUILD))
    result = json.loads(pin.read(folder/"generation.json", 1 << 20))
    check(result["inputs_sha256"] == BUILD and result["output_sha256"] == projection.MODEL and
          source["arm"]["revision"] == pin.ARM["new"][0] and
          source["command"] == source["arm"]["commands"][1].split() and source["empty_initial_cache"]
          and source["release"]["archive"] == pin.SAIL["0.19"][1], "different Sail build")
    generated = folder/"arm-v9.4-a"
    pin.read(generated/"LICENSE", 65536, "121df4677b246ccb78e33f257c131ee6164067a52c01235bd3d272c82e44dcc4")
    pin.read(generated/"UPSTREAM-LICENSE", 65536, "470baad1c30585afbc64c987c08e122895c89a597052a09df50f1a640b12e2c1")
    with (generated/"armv9.c").open("rb") as f:
        check(hashlib.file_digest(f,"sha256").hexdigest() == projection.MODEL and
              (generated/"armv9.c").stat().st_size == result["output_bytes"], "different C emission")
    with (folder/"build.log").open("rb") as f:
        check(hashlib.file_digest(f,"sha256").hexdigest() == result["build_log_sha256"], "different build log")
    return result


def handlers(bundle, folder, record):
    obs = json.loads(pin.read(bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    for i,label in enumerate(("old","new")):
        model = (OLD,projection.MODEL)[i]
        report = json.loads(pin.read(folder/("handler-"+label+".json"), 2 << 20, HANDLERS[i]))
        check(report["model"] == model and report["scratch"]["model_sha256"] == model and
              report["reserved_sha256"] == digest(pin.read(HERE/"SailReserved.lean", 1 << 16)) and
              report["clauses"] == 1036 and report["predicates"] == 288 and
              report["transfers"] == 2560 and report["branch_paths"]["paths"] == 196 and
              report["scratch"]["static_cells"] == {"sail_int":1194,"lbits":489},
              "wrong handler coverage")
        seen = report["observations"]
        dispatch = report["dispatch"]
        assignments = {key: [row[0] for row in rows] for key,rows in dispatch.items()}
        check({key: len(tags) for key,tags in assignments.items()} == seen["groups"] and
              sorted(tag for tags in assignments.values() for tag in tags) == list(range(1,1037)) and
              len({v for rows in dispatch.values() for _,a,b in rows for v in (a,b)}) == 2072,
              "different dispatch storage")
        if i == 0:
            layout = assignments
        else:
            check(assignments == layout, "different dispatch order")
        for key in ("execution","decoder"):
            received = seen["definitions"][key]
            expected = obs["definitions"][key]
            check(received.keys() == expected.keys(), "changed body set")
            for name,pair in received.items():
                sym, source, before, after = record["bindings"][key][name]
                check([source,before] == expected[name] and pair == [source,(before,after)[i]],
                      "different paired Sail or generated C body "+sym)
        check(seen | {"definitions": obs["definitions"]} == obs, "different semantic results")
        probe = json.loads(pin.read(folder/("probe-"+label+".json"), 1 << 20, PROBES[i]))
        start, last, mask, count = (9,5,0,0) if i else (0,0,0x1000003f,633)
        check(probe["model"] == model and probe["observed"] ==
              dict(cases=1308,taken=633,initial=start,prefix_kind=last,prefix_mask=mask,
                   reset=True,different=count), "changed probe")
        if i == 0:
            baseline, requests = report["exports"], probe["requests"]
        else:
            check(report["exports"] == baseline and probe["requests"] == requests, "different exports")


def machine(bundle, folder):
    inputs = generation(folder/"toolchain")
    arm = folder/"arm64"
    proofs = arm/"replay"
    record = json.loads(pin.read(proofs/"observations.json", 2 << 20, projection.REPORT))
    coverage = json.loads(pin.read(arm/"inventory.json", 16 << 20, projection.CENSUS))
    projection.verify_observations(record,coverage)
    check(record["old_sha256"] == OLD, "changed archived model")
    pair = json.loads(pin.read(arm/"helper-new.json", 1 << 20))
    checks = pair.pop("controls")
    check(pair.pop("location_offsets") == record["recording"]["locations"] and
          pair == record["recording"]["binding"] and len(set(checks["rejected"])) == 15 and
          checks["synthetic"] == dict(relocated_assertions=55,renumbered=2694,static_cells=932),
          "different helper results")
    handlers(bundle,arm,record)
    result = replay.checked_proof(bundle, proofs, projection.REPORT)
    check(result["trusted"] == 827 and (arm/"cold.json").is_file(),
          "expected separately replayed dependency and extension ledgers")
    logs = json.loads(pin.read(arm/"cold.json", 8 << 20))
    base, full, memory, helpers, saved = replay.operands.branch_replay.inputs(bundle)
    check(logs.keys() == full.keys() | memory.keys() | helpers.keys(), "incomplete dependency ledger")
    replay.operands.bodies.verify({k:logs[k] for k in full}, base)
    deps = {k:logs[k] for k in helpers}
    replay.operands.branch_replay.helpers.verify_extension(deps, {k:logs[k] for k in memory})
    check(deps == saved["reports"], "different branch dependencies")
    print("Matched",inputs["output_bytes"],"bytes by recorded digest,",result["prior"],
          "dependencies,",result["extension"],"extension modules and",result["conclusions"],
          "conclusions.",flush=True)


COMPARISON = "994b68ff2f39fdc8d6bece3811fc5ea221078fcebbaebaa0a90183563e9bcc85"
RECORDINGS = "9863d270872a81a283b2026b71e3d545f113f476171c35aa3a31fb04e563df42"
PROFILES = ("3ab2957f589b58e671f71ee6983c401b9d0f02fb0f658d6f5068fddaafac31bd",
            "0bf2777216f3632854096d96bdebb23fd634475d913b19ebf4920119d79bff27")
CALLBACKS = ("8b076bed6a29e7a633a3dcbd47e493e31a999e43b4d33380842dbde4ec59a338",
            "d07825564375ff439f090f4f19c78c25d85256e45dc0fe30bf2241872fcf5d24")


def recordings(folder):
    """Bind saved summaries to the two probed objects and four native recordings.

    The separate recording archive carries the actual channels. Use
    regenerated_run.py --compare for a byte-by-byte replay against those channels.
    """
    native = folder/"native"
    info = json.loads(pin.read(native/"comparison.json", 2 << 20, COMPARISON))
    check(info["steps"] == 20_069_979 and info["final_pc"] == 0x340000000 and
          info["packet_bytes"] == 1_303_714_456 and len(bytes.fromhex(info["result"])) == 96 and
          info["instruction_sha256"] == "365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27"
          and info["differing_kinds_segmented"] == 20_068_840 and
          info["differing_kinds_continuous"] == 20_068_072 and info["differing_flag_bits"] == 0 and
          digest(bytes.fromhex(info["result"])) ==
          "66a7bcec79e9e38a82302f156ae1e215bceede3b21f9340c361c49dacf31e72a",
          "incomplete comparison")
    pin.read(HERE/"BranchSegments.lean", 1 << 20, info["proof_sha256"])
    for name, sha in info["observations"].items():
        check(Path(name).name == name, "invalid observer path")
        pin.read(HERE/name, 1 << 20, sha)
    visible = None
    for key, label, model, boot, final in (("snapshot","old",OLD,"DIRCALL","DIRCALL"),
            ("regenerated","new",projection.MODEL,"RESET","RET")):
        comp = info[key]
        check(comp["continuous_samples"] == info["steps"]+1 and
              comp["segmented_samples"] == info["steps"]+33 and comp["repeated_openings"] == 32 and
              sum(comp["changed_fallthroughs"]) == (800 if label == "new" else 0),
              "different segment boundaries")
        probe = json.loads(pin.read(folder/"arm64"/("probe-"+label+".json"), 1 << 20))
        check(comp["model_sha256"] == model and comp["object_sha256"] == probe["object"],
              "unrelated probe model")
        observed = json.loads(pin.read(folder/"arm64"/("callbacks-"+label+".json"),
                                       65536, CALLBACKS[int(label=="new")]))
        profile = json.loads(pin.read(folder/"arm64"/("profile-"+label+".json"),
                                      65536, PROFILES[int(label=="new")]))
        guards = profile["observed"]
        check(profile["model"] == model and profile["object"] == probe["object"] and
              profile["trusted_object"] is False and
              guards["cases"] == [320,768,768] and guards["changes"] == [160,192,192] and
              (guards["BRBFCR_EL1"] >> 7) & 1 == 0 and (guards["MDCR_EL3"] >> 32) & 3 == 0 and
              guards["PMBLIMITR_EL1"] & 1 == 0, "different boot profile or branch effects")
        for name in ("branch_profile_probe.c", "vector_sail.c"):
            pin.read(HERE/name, 1 << 20, profile["sources"][name])
        check(profile["sources"]["kind.h"] == observed["inputs"]["kind.h"],
              "different branch enumeration")
        passed = observed["accepted"]
        check(observed["model"] == model and len(observed["refused"]) == 16 and
              passed["events"] == 17315 and passed["delta_sizes"] == 98 and
              passed["fetch_orders"] == 24 and passed["lengths_by_direction"] == 130 and
              passed["branch_forms"] == 40, "different callback probe")
        pin.read(HERE/"callback_fixture.c",65536,observed["inputs"]["callback_fixture.c"])
        if label == "old":
            initial = passed["streams"]
        else:
            check(initial == passed["streams"],"different callback outputs")
        for mode in ("segments","continuous"):
            report = comp["recordings"][mode]
            path = native/(("snapshot-" if label == "old" else "")+mode)
            build = json.loads(pin.read(path/"build.json", 1 << 20, report["build_sha256"]))
            row = json.loads(pin.read(path/"report.json", 2 << 20, report["report_sha256"]))
            check(all(observed["inputs"][k] == build["inputs"][k]
                      for k in ("step_stream.h","regenerated_run.h","kind.h")), "different observer build")
            check(build["inputs"]["armv9.c"] == model and build["object_sha256"] == probe["object"]
                  and build["executable_sha256"] == report["executable_sha256"], "different C build")
            check(row["full_schedule"] and row["mode"] == mode and row["profile"] == key and
                  row["uninterrupted"] == (mode == "continuous") and row["model_sha256"] == model and
                  row["observation_sources"] == info["observations"] and
                  row["packet_reference_sha256"] == info["instruction_sha256"] and
                  all(row[field] == info[field] for field in ("steps","final_pc","result","packet_bytes")),
                  "different native results")
            rows = row["observations"]
            check(len(rows) == (1 if mode == "continuous" else 33) and rows[0]["boot"] == boot and
                  rows[-1]["final"] == final and sum(r["steps"] for r in rows) == info["steps"],
                  "different branch results")
            if mode == "continuous":
                check(rows[0]["branch_sha256"] == comp["continuous_sha256"], "different branch stream")
            if label == "new" and mode == "segments":
                check(row["derived_splice"]["branch_sha256"] == comp["continuous_sha256"] and
                      row["derived_splice"]["changed_fallthroughs"] == comp["changed_fallthroughs"],
                      "incorrect splice")
            view = [row["matched_packets"], [{k:v for k,v in r.items() if k != "request"}
                                             for r in row["visible"]]]
            if visible is None:
                visible = view
            check(view == visible, "different observed state")
    print("Matched four recording reports and their build identities.", flush=True)


def companion(folder, path):
    root = folder/"native"
    meta = json.loads(pin.read(root/"recordings-metadata.json", 1 << 20, RECORDINGS))
    files = {name:sha for name,sha in meta["recordings"].items()
             if name.startswith("recordings/")}
    check(files["recordings/comparison.json"] == COMPARISON, "different native comparison")
    for mode in ("segments","continuous","snapshot-segments","snapshot-continuous"):
        for name in ("build.json","report.json"):
            pin.read(root/mode/name, 2 << 20, files[f"recordings/{mode}/{name}"])
    if path:
        with path.open("rb") as f:
            check(path.stat().st_size == meta["bytes"] and
                  hashlib.file_digest(f,"sha256").hexdigest() == meta["sha256"],
                  "wrong recording archive")
        with ZipFile(path) as z:
            check(len(z.infolist()) == meta["entries"] and
                  sum(row.file_size for row in z.infolist()) == meta["unpacked_bytes"] and
                  digest(z.read(meta["prefix"]+"contents.sha256")) == meta["manifest_sha256"],
                  "wrong recording manifest")
        print("Matched the complete recording ZIP and its file list.", flush=True)


def scalar(bundle, folder):
    subprocess.run(["sh", S1/"corevc_scalar.sh", "identity", "--bundle", bundle,
                    "--check-report", folder/"scalar/identity.json"], cwd=ROOT, check=True)
    subprocess.run(["sh", S1/"corevc_entry.sh", "--bundle", bundle,
                    "--check-report", folder/"entry/entry.json"], cwd=ROOT, check=True)
    subprocess.run(["bash", S1/"corevc_mixed.sh", "--bundle", folder/"mixed",
                    "--check-report", folder/"mixed/report.json"], cwd=ROOT, check=True)
    subprocess.run(["bash", S1/"corevc_structured.sh", "--bundle", folder/"structured/bundle",
                    "--check-report", folder/"structured/structured.json"], cwd=ROOT, check=True)
    for tool, args in [
        ("nested_loan/borrow_chain", ["--audit","archive","--bundle",folder/"ownership"]),
        ("nested_loan/borrow_certificate", ["--bundle",folder/"ownership"]),
        ("nested_loan/borrow_certificate_link", ["--bundle",folder/"ownership"])]:
        subprocess.run([sys.executable,"-OB",S1/(tool+".py"),*args], cwd=ROOT, check=True)


def reextract(bundle, root):
    """Repeat the Sail and C readers using only the packet's input files."""
    if __package__:
        from . import regenerate_sail, regenerated_handlers as handlers
    else:
        import regenerate_sail
        import regenerated_handlers as handlers

    sources = root/"inputs"
    old, new = (sources/side/"arm-v9.4-a" for side in ("old","new"))
    releases = sources/"releases"
    archive = releases/"sail-0.19.tbz"
    preflight = pin.audit(old, new, releases/"sail-0.17.1.tbz", archive, bundle)
    prior = pin.read(bundle/"arm64/preflight/sail-preflight.json", 2 << 20,
                     "953c376f131162e16864d56aae0316243eacc91b681ce9af9d9d9bcee56ba8de")
    check((json.dumps(preflight,sort_keys=True,separators=(",",":"))+"\n").encode() == prior,
          "different preflight")
    tool = root/"toolchain"
    observed = root/"arm64/replay"
    with TemporaryDirectory(prefix="makoto-sail-library-") as tmp:
        library = Path(tmp)/"lib"
        staged = regenerate_sail.stage_library(archive, library)
        check(staged == json.loads(pin.read(tool/"inputs.json",1 << 20,BUILD))["release"],
              "different release library")
        args = argparse.Namespace(bundle=bundle, old=old, new=new, library=library, step_inputs=observed,
            model=tool/"arm-v9.4-a/armv9.c", snapshot=new/"snapshots/c/armv9.c.gz")
        report, first, second = projection.extract(args)
    check(projection.canonical(report) == pin.read(observed/"observations.json",2 << 20,projection.REPORT),
          "changed paired projections")
    complete = projection.census.inventory(first, second, report["groups"], complete=True)
    projection.verify_observations(report, complete)
    check(digest(projection.canonical(complete)) == projection.CENSUS, "changed C definition inventory")
    proofs = handlers.read_proofs(bundle)
    original = json.loads(pin.read(bundle/"arm64/observations.json", 1 << 20,pin.OBSERVATIONS))
    _, code, _ = pin.arm(new,"new")
    for i,model in enumerate((first,second)):
        live = handlers.observe(proofs, original, code, model, new/"src/instrs64.sail")
        check(digest(projection.canonical(live)) == HANDLERS[i], "changed handler extraction")
    print("Reconstructed the Sail and C projections, inventory and both handler reports.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", required=True, type=Path)
    p.add_argument("--recordings",type=Path,
                   help="check the SHA-256 and manifest of the separate recording ZIP")
    p.add_argument("--reextract",action="store_true",
                   help="use both Arm revisions, Sail releases and C models to rebuild projections")
    args = p.parse_args()
    root = args.packet.resolve(strict=True)
    verify_files(root)
    for side in ("old","new"):
        pin.arm(root/"inputs"/side/"arm-v9.4-a",side)
    for v,(_,sha) in pin.SAIL.items():
        pin.read(root/"inputs/releases"/("sail-"+v+".tbz"),32 << 20,sha)
    pin.read(root/"inputs/new/arm-v9.4-a/snapshots/c/armv9.c.gz",32 << 20,
             "44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e")
    with TemporaryDirectory(prefix="makoto-bindings-") as tmp:
        path = root/"base.zip"
        data = pin.read(path, 16 << 20, BASE)
        with ZipFile(BytesIO(data)) as z:
            z.extractall(tmp)
        bundle = Path(tmp)/"qualification-field-20261220"
        scalar(bundle,root/"s1")
        machine(bundle,root)
        recordings(root)
        companion(root,args.recordings)
        if args.reextract:
            reextract(bundle, root)
    print("Saved bindings checked. No compiler, prover or emulator executed.")


if __name__ == "__main__":
    main()
