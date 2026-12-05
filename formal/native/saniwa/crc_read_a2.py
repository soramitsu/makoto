"""Produce or independently replay complete hardware CRC read proofs for signed Norito."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.module_identity import assert_objects, closure
from release.string_results import archived
from saniwa import concrete_a2 as a2

IMAGE = "25b4ccf4b1b1364ea2479dfe7aae998ab6f159b6ad8a9695d0fa4e6066e268cb"
CORE = "4d3ecb4aea3e1f02ef406f3b74cd00a5244c46eec9b76174c20ec7cb818c0508"
OFUDA = "sha256:5aff7d23da19cd8fdbb9c63c04f1e459b56868aff9208a37342e32a6d12efa8b"
MODULES = "feb727fd5ff5b34d4bd100f455c4b0ea9f75c4cc5bb82b8cd2f468ff29216570"
NAME = "Norito.Release.CrcFullRead."
FORBIDDEN = [NAME + n for n in ("originalBytes", "fromCall", "value", "refines")] + ["MakotoEvidence.ev"]
ARGUMENTS = """(orig : Mem) (src : Word) (n : Nat) (sp : Int) (lr : Word)
    (d : Nat → Word) (regs : Regs)"""
DOMAIN = """src.toNat + n < 2^64 → ((src.toNat : Int) + n ≤ sp - 32 ∨ sp ≤ (src.toNat : Int)) →"""
EXECUTION = "Execution orig src n sp lr d regs ret"
EFFECT = "CrcCopyResult.Run orig src.toNat none n (sp-32) 32 ret (CrcReadEntry.save orig sp d)"
VALUE = "ret = CrcCopyResult.checksum (readBytes orig src n)"
CLAIMS = (
    ("exists", f"∀ {ARGUMENTS}, {DOMAIN}\n    ∃ ret, {EXECUTION} ∧ {EFFECT} ∧ {VALUE}"),
    ("returns", f"∀ {ARGUMENTS} (ret : Word), {EXECUTION} → {DOMAIN}\n    {EFFECT} ∧ {VALUE}"),
)
OPEN = """open Norito.Release Norito.Release.CrcFullRead Makoto.Crc64
open Norito.Release.CrcCopy (Mem)
open Norito.Release.CrcReadLaneTail (Regs)
"""


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def inputs(args):
    report, tree = archived(args.proof)
    image = Image(args.image)
    require(sha(image.data) == report["image_sha256"] == IMAGE and
            sha(args.core.read_bytes()) == report["signed"]["signed_core_sha256"] == CORE and
            digest("ofuda", args.ofuda.read_bytes()) == report["signed"]["ofuda"] == OFUDA,
            "different signed release inputs")
    pc, code = image.symbol("_mk_crc64_xz_copy")
    require(len(code) == 984*4 and pc == report["call"]["target"] and sha(code) == report["helper_sha256"],
            "different linked hardware CRC")
    certificate = json.loads(args.ofuda.read_bytes())
    require(certificate["core"] == digest("core", args.core.read_bytes()) and
            certificate["summary"] == {"total": 2804, "proved": 2804, "assumed": 0, "open": 0},
            "different source proof inventory")
    paths = [tree, tree/"imports", PIN/".lake/build/lib/lean"]
    objects = closure([tree/"CrcFullRead.olean"], paths, artifact_roots=paths)
    require(sha(canonical(objects)) == MODULES, "different hardware CRC proof modules")
    assert_objects({k:report["compiled_modules"][k] for k in objects}, objects)
    source = (HERE.parent/"release/crc_full_read.lean.inc").read_text()
    require(sha(source.encode()) == objects["CrcFullRead"]["source_sha256"], "different hardware CRC theorem")
    return pc, sha(code), objects, paths, source


def sources(source):
    basis, sep, rest = source.partition("private theorem originalBytes")
    require(bool(sep) and rest.count("#print axioms fromCall") == 1, "missing CRC declarations")
    basis += "\nend Norito.Release.CrcFullRead\n"
    proofs = sep + rest.split("#print axioms fromCall")[0]
    goals = ("import HardwareCrcBasis\nnamespace MakotoPkg.Goals\n" + OPEN +
             "\n".join(f"def G{i} : Prop := {claim}\n" for i, (_, claim) in enumerate(CLAIMS, 1)) +
             "end MakotoPkg.Goals\n")
    heading = source[source.index("namespace Norito.Release.CrcFullRead"):source.index("abbrev Byte")]
    # The endpoint and its private helper exist only on the producer side.
    wrapper = "import MakotoPkg.Goals\n" + heading + proofs + "\nend Norito.Release.CrcFullRead\n"
    conclusions = ("exact @Norito.Release.CrcFullRead.fromCall",
                   "intro m s n sp lr bank regs ret run bound privateStack\n"
                   "  exact ⟨Norito.Release.CrcFullRead.refines run bound privateStack, "
                   "Norito.Release.CrcFullRead.value run bound privateStack⟩")
    wrappers = [wrapper + f"theorem MakotoEvidence.ev : MakotoPkg.Goals.G{i} := by\n  {term}\n"
                for i, term in enumerate(conclusions, 1)]
    return basis, goals, wrappers


def private_base(folder, tools, pc, machine, objects, paths, models):
    folder.mkdir()
    names = sorted(set(objects) - {"CrcFullRead"})
    files = {}
    for name in names:
        module = Path(*name.split("."))
        location = next(root for root in paths if (root/module.with_suffix(".olean")).is_file())
        for suffix, field in ((".lean", "source_sha256"), (".olean", "object_sha256")):
            rel = module.with_suffix(suffix)
            home = PIN if suffix == ".lean" and location == paths[-1] else location
            contents = (home/rel).read_bytes()
            require(sha(contents) == objects[name][field], "substituted CRC module " + str(rel))
            (folder/rel).parent.mkdir(exist_ok=True, parents=True)
            (folder/rel).write_bytes(contents)
            files[rel] = sha(contents)
    for name, src in zip(("HardwareCrcBasis", "MakotoPkg.Goals"), models[:2], strict=True):
        a2.compile_lean(tools, folder, [folder], name, src)
        names.append(name)
        for ext in (".lean", ".olean"):
            rel = Path(*name.split(".")).with_suffix(ext)
            files[rel] = sha((folder/rel).read_bytes())
    base = digest("base", canonical({
        "profile":"norito-crc-read/1", "image":IMAGE, "core":CORE, "certificate":OFUDA,
        "machine":machine, "pc":pc, "kernel":tools["kernel_identity"], "qualified_modules":MODULES,
        "base_modules":{str(k):v for k,v in files.items()},
    }))
    goals = [dict(name=name, ordinal=i, id=f"crc64_read_{IMAGE}::pc{pc}#s1.assert.{i}",
                  digest=digest("goal", canonical([base, name, claim]))) for i, (name, claim) in enumerate(CLAIMS,1)]
    return base, goals, names, files


def check_files(folder, expected):
    found = {file.relative_to(folder):sha(file.read_bytes()) for file in folder.rglob("*") if file.is_file()}
    require(found == expected, "private CRC admission modules changed")


def run(args, stage):
    tools, decoder = a2.toolchain()
    output = stage/"evidence"
    output.mkdir()
    prepared = inputs(args)
    models = sources(prepared[-1])
    if args.evidence is None:
        with tempfile.TemporaryDirectory(dir=stage) as tmp:
            work = Path(tmp)
            root = work/"base"
            base, goals, _, files = private_base(root, tools, *prepared[:-1], models)
            for goal, wrapper in zip(goals, models[2], strict=True):
                own = work/goal["name"]
                own.mkdir()
                a2.compile_lean(tools, own, [root, own], "Wrapper", wrapper)
                a2.export(tools, root, own/"Wrapper.olean", output/f"{goal['ordinal']}.a2.json", base, goal)
            check_files(root, files)
    else:
        for i in range(1,len(CLAIMS)+1):
            path = args.evidence/f"{i}.a2.json"
            with path.open("rb") as stream:
                raw = stream.read(134_217_729)
            require(len(raw) <= 134_217_728, "oversized CRC A2 object")
            (output/path.name).write_bytes(raw)
    # Regenerate the propositions and their environment after the producer has exited.
    prepared = inputs(args)
    models = sources(prepared[-1])
    evidence = {}
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        work = Path(tmp)
        root = work/"base"
        base, goals, modules, files = private_base(root, tools, *prepared[:-1], models)
        worker = a2.prepare_worker(tools, work/"worker")
        for goal in goals:
            file = output/f"{goal['ordinal']}.a2.json"
            counts = a2.decode(decoder, base, goal, file)
            require(counts["auxiliary_declarations"] > 0, "CRC endpoint has no delivered proof declarations")
            verdict = a2.admit(tools, worker, root, base, goals, goal["ordinal"], file, modules, FORBIDDEN, label=goal["name"])
            require(verdict.get("verdict") == "accepted", "CRC evidence rejected: " + str(verdict))
            evidence[goal["name"]] = {**goal, **counts, "evidence_sha256":sha(file.read_bytes()), "verdict":verdict}
        goal = goals[0]
        false_object = dict(base=base, decls=[], evidence=1, exprs=[["c",2,[]]], levels=[],
                            names=[["a"],["s",0,"Nat"],["s",1,"zero"]], profile="saniwa/0.1",
                            proof=0, goal={"id":goal["id"], "digest":goal["digest"]})
        wrong = work/"changed-term.a2.json"
        wrong.write_bytes(canonical(false_object))
        wrong_term = a2.admit(tools, worker, root, base, goals, 1, wrong, modules, FORBIDDEN, label="exists")
        require(wrong_term == {"verdict":"rejected", "reason":"kernel refused declaration"},
                "incorrect hardware CRC term was not rejected by the kernel")
        check_files(root, files)
    return dict(image_sha256=IMAGE, core_sha256=CORE, ofuda=OFUDA, helper_pc=prepared[0],
                helper_sha256=prepared[1], instructions=984, qualified_module_closure=MODULES,
                proof_receipt_sha256=sha(args.proof.read_bytes()), base=base, kernel=tools["kernel_identity"],
                goals=evidence, wrong_term=wrong_term, proof_directory=stage.name, mode="replay" if args.evidence else "produce",
                domain="The read-only CRC helper on a mapped nonwrapping span disjoint from its 32-byte private stack.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "ofuda", "proof", "out"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--evidence", type=Path, help="directory with the two delivered A2 objects")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    stage = Path(tempfile.mkdtemp(dir=args.out.resolve(), prefix="proofs-"))
    result = run(args, stage)
    write_json(stage/"crc-read-a2.json", result)
    write_json(args.out/"crc-read-a2.json", result)
    print("Saniwa accepted hardware CRC progress and every normal return.")
