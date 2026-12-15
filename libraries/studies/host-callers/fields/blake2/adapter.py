"""Check the linked BLAKE2 proof IDs and a separate digest comparison library."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from . import runtime
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import qualify_export, require

HERE = Path(__file__).resolve().parent
TESTS = list(runtime.VISITS)
OPEN = {
    "streaming_block_edges_and_forks": (31, 52),
    "personalized_512_digest_and_range_rollback": (13,),
    "streamed_512_crosses_a_full_block": (20,),
    "range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically": (55,),
    "personalized_256_resumes_after_a_full_block": (27,),
}


def compare_linked(before, after, work):
    original, current = ({k: r["class"] for k, r in rows.items()} for rows in (before, after))
    prior, proved = ({k for k, r in rows.items() if r["replayed"]} for rows in (before, after))
    gained = {
        "blake2::update#s41.overflow.1",
        "blake2::update#s64.overflow.1",
        "blake2::streaming_block_edges_and_forks#s41.assert.1",
        "blake2::streamed_512_crosses_a_full_block#s11.assert.1",
        "blake2::range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically#s22.assert.1",
        "blake2::range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically#s66.assert.1",
        "blake2::personalized_256_resumes_after_a_full_block#s26.assert.1",
    }
    gained.update(f"blake2::{fn}#s{n}.assert.1" for fn, steps in {
        "output_width_and_block_boundaries": (5, 11, 17, 23, 29, 35),
        "bounded_digest": (10,),
        "personalized_256_resumes_after_a_full_block": (25,),
        "blake2s_block_and_finalization_boundaries": (3, 7, 11, 15, 19, 23),
    }.items() for n in steps)
    test_ids = {k: kind for k, kind in original.items() if k.split("#")[0].split("::")[-1] in TESTS}
    require(test_ids.items() <= current.items() and prior.intersection(current) <= proved
            and proved.intersection(original) - prior == gained,
            "Review changed BLAKE2 coverage or reopened IDs")
    # The compression and serialization loops changed. Inside the original
    # tests only these three additional loop invariants are allowed.
    old, new = [(work / variant / "blake2/src/blake2.mkt").read_text(encoding="utf-8")
                for variant in ("prior", "trial")]
    for fact in ("state.bytes as int <= n as int", "initial.inner.bytes as int <= i as int",
                 "expected.bytes as int <= i as int"):
        line = f"        invariant {fact}\n"
        require(new.count(line) == 1, f"Review BLAKE2 test invariant {fact}")
        new = new.replace(line, "")
    require(runtime.TEST.findall(old) == runtime.TEST.findall(new), "Changed BLAKE2 tests")
    print(f"Linked BLAKE2 replayed {len(prior)}/{len(before)} before and {len(proved)}/{len(after)} after. "
          f"All {len(gained)} gains confirmed. Six test assertions remain open.", flush=True)


def extract(source, dest):
    """Add a checked output-buffer API for the three fixed-array results."""
    body = (source / "src/blake2.mkt").read_text(encoding="utf-8")
    spec = (source / "src/blake2.spec.mkt").read_text(encoding="utf-8")
    require([name for name, _ in runtime.TEST.findall(body)] == TESTS, "Review the BLAKE2 test inventory")
    # Keep every fully proved test in the sanitizer and locked-release runs.
    body = runtime.TEST.sub(lambda m: "" if m[1] in OPEN else m[0], body)
    require(body.count("#[test]") == len(TESTS) - len(OPEN) and body.count("pub fn ") == 13,
            "Review the BLAKE2 implementation inventory")
    for name, arg, ty, size in [("finish", "s", "Stream", 32),
                                ("finish512", "s", "Stream512", 64),
                                ("blake2s256", "data", "[u8]", 32)]:
        signature = f"pub fn {name}({arg}: &{ty}) -> [u8; {size}]"
        prefix = signature + "\n    ensures result == "
        require(body.count(signature + " {") == spec.count(prefix) == 1,
                f"Review {name} declaration and contract")
        expression = spec.split(prefix)[1].split(";\n", 1)[0]
        adapter = f"pub fn {name}_into({arg}: &{ty}, out: &mut [u8]) -> bool"
        spec += f"""
{adapter}
    ensures result == (out.len() == {size})
    ensures !result ==> out == old(out)
    ensures result ==> out == {expression}.subrange(0, {size});
"""
        body += f"""
{adapter} {{
    if out.len() != {size} {{ return false; }}
    let digest = {name}(&{arg});
    let mut i: usize = 0;
    while i < {size}
        invariant i <= {size}
        invariant out.subrange(0, i) == digest.subrange(0, i)
        decreases {size} - i
    {{
        out[i] = digest[i];
        i += 1;
    }}
    true
}}
"""
    # Preserve all thirteen linked contracts and both examples for each one.
    extra = (HERE / "paired.mkt.in").read_text(encoding="utf-8")
    require(spec.count("example ") == 26 and extra.count("example ") == 6,
            "Review the BLAKE2 example inventory")
    spec += "\n" + extra
    (dest / "src").mkdir(parents=True)
    shutil.copyfile(HERE / "Kamotsu.toml.in", dest / "Kamotsu.toml")
    (dest / "src/blake2.mkt").write_text(body, encoding="utf-8")
    (dest / "src/blake2.spec.mkt").write_text(spec, encoding="utf-8")


def controls(tool, work, env, inventory):
    """Reject each false edit in an independent copy of the full linked source."""
    for fn, before, after, suffixes in [
        ("update", "> u64::MAX - s.bytes", ">= u64::MAX - s.bytes", ["s15.postcondition.1"]),
        ("update", "s.bytes += 1;", "s.bytes += 2;", ["s17.invariant_preserved.2", "s41.overflow.1"]),
        ("update", "s.bytes += count as u64;", "s.bytes += end as u64;",
         ["s46.invariant_preserved.2", "s64.overflow.1"]),
        ("compress", "h[0] ^ v[0] ^ v[8]", "h[0] ^ v[0] ^ v[9]", ["s84.postcondition.1"]),
        ("final_words32", "data.len() as% u64, true", "data.len() as% u64, false", ["s33.postcondition.1"]),
        ("initialize32", "count >> 32", "count >> 33", ["s51.postcondition.1"]),
        ("with_person", "h[7] ^= p[1];", "h[7] ^= p[0];", ["s17.postcondition.1"]),
        ("write_digest", "out[i] = bytes[i];", "out[i] = out[i];", ["s3.invariant_preserved.2"]),
    ]:
        item = f"blake2::{fn}"
        ids = [key for key in inventory if key.startswith(item + "#")]
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            trial = Path(tmp)
            for name in ("blake2", "harness"):
                shutil.copytree(work / "trial" / name, trial / name,
                                ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            path = trial / "blake2/src/blake2.mkt"
            changed = edit(path.read_text(encoding="utf-8"), fn, before, after)
            path.write_text(changed, encoding="utf-8")
            proc = subprocess.run([tool, "--message-format", "json", "prove",
                                   "--native-proofs", "--item", item],
                                  cwd=trial / "harness", env=env, capture_output=True, text=True)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            expected = [item + "#" + suffix for suffix in suffixes]
            require(outcomes(rows, proc.returncode, expected) == ids
                    and all(r["class"] == inventory[r["id"]]["class"] for r in rows if r["kind"] == "obligation"),
                    f"Changed {fn} inventory")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)


def run(tool, compiler, work, env, args, before, after):
    compare_linked(before, after, work)
    runtime.run(tool, work / "trial", env)
    if args.controls:
        controls(tool, work, env, after)
    package = work / "adapter/blake2"
    extract(work / "trial/blake2", package)
    qualify_export(tool, package, env, goals=833, cases=37, profile="makoto-linear/4",
                   capabilities=[], native=True, sanitize=args.sanitize)
    module = work / "module.json"
    with module.open("wb") as stream:
        subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                       check=True, cwd=work, env=env)
    subprocess.run([sys.executable, "-B", HERE / "compare.py", module,
                    work / "trial/blake2/src/blake2.mkt"], check=True, env=env)
