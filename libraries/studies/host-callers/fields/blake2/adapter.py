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
    "range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically": (55,),
}


def compare_linked(before, after, work):
    original, current = ({k: r["class"] for k, r in rows.items()} for rows in (before, after))
    prior, proved = ({k for k, r in rows.items() if r["replayed"]} for rows in (before, after))
    # Match statements, including the safety checks next to the assertions.
    # The new proof blocks reuse some old statement numbers for different claims.
    moved = {
        "streaming_block_edges_and_forks": {31: 37, 34: 40, 35: 41, 37: 46, 41: 50, 43: 56, 52: 67},
        "streamed_512_crosses_a_full_block": {20: 28},
        "personalized_256_resumes_after_a_full_block": {18: 21, 25: 28, 26: 29, 27: 30},
    }
    old, new = [(work / variant / "blake2/src/blake2.mkt").read_text(encoding="utf-8")
                for variant in ("prior", "trial")]
    require(runtime.TEST.findall(old) == runtime.TEST.findall(runtime.original_tests(new)),
            "Changed BLAKE2 tests")
    sites = {}
    for key, kind in original.items():
        item, suffix = key.split("#")
        name = item.split("::")[-1]
        if name not in TESTS:
            continue
        step, label = suffix.split(".", 1)
        number = int(step.removeprefix("s"))
        target = moved.get(name, {}).get(number, number)
        new_key = f"{item}#s{target}.{label}"
        require(current.get(new_key) == kind, f"Missing BLAKE2 test goal {key} at {new_key}")
        sites[key] = new_key
    remaining = {f"blake2::{name}#s{step}.assert.1" for name, steps in OPEN.items() for step in steps}
    require(len(set(sites.values())) == len(sites) and current.keys() - proved == remaining
            and remaining <= sites.keys() - prior and prior.intersection(current) <= proved,
            "Review changed BLAKE2 coverage or reopened IDs")
    # The two implementation counters moved into the pending-block helper.
    require(original.keys() - prior - sites.keys() == {
        "blake2::update#s41.overflow.1", "blake2::update#s64.overflow.1",
    }, "Review original BLAKE2 implementation gaps")
    assertions = [v for k, v in sites.items() if original[k] == "assert"]
    require(len(assertions) == 27 and sum(key in proved for key in assertions) == 26,
            "Review original BLAKE2 assertion coverage")
    print(f"Linked BLAKE2 replayed {len(prior)}/{len(before)} before and {len(proved)}/{len(after)} after. "
          "26 of 27 original assertions replayed.", flush=True)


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
    shutil.copyfile(source / "src/blake2.proof.mkt", dest / "src/blake2.proof.mkt")
    shutil.copyfile(HERE / "Kamotsu.toml.in", dest / "Kamotsu.toml")
    (dest / "src/blake2.mkt").write_text(body, encoding="utf-8")
    (dest / "src/blake2.spec.mkt").write_text(spec, encoding="utf-8")


def controls(tool, work, env, inventory):
    """Reject each false edit in an independent copy of the full linked source."""
    for fn, before, after, suffixes in [
        ("push", "(byte as u64)", "(0u8 as u64)", ["s30.assert.1"]),
        ("streaming_block_edges_and_forks", "assert ok && actual == expected;",
         "assert ok && actual != expected;", ["s37.assert.1"]),
        ("streaming_block_edges_and_forks", "assert ok && prefix != extended;",
         "assert ok && prefix == extended;", ["s67.assert.1"]),
        ("streamed_512_crosses_a_full_block", "assert ok && expected == digest;",
         "assert ok && expected != digest;", ["s28.assert.1"]),
        ("personalized_256_resumes_after_a_full_block", "assert actual == expected;",
         "assert actual != expected;", ["s30.assert.1"]),
        ("update", "> u64::MAX - s.bytes", ">= u64::MAX - s.bytes", ["s15.postcondition.1"]),
        ("extend", "i % 8", "i % 7", ["s1.invariant_preserved.2"]),
        ("absorb", "let offset = (s.bytes % 128) as usize;", "let offset = (s.bytes % 64) as usize;",
         ["s14.postcondition.1", "s15.precondition.2", "s20.postcondition.1"]),
        ("personalized_512_digest_and_range_rollback", "[97, 98, 99]", "[97, 98, 98]", ["s13.assert.1"]),
        ("update", "s.bytes += count as u64;", "s.bytes += end as u64;",
         ["s48.invariant_preserved.2", "s66.overflow.1"]),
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

    # The contract for updates spanning blocks checks the byte count.
    # Require the runtime comparison to catch a short pending block.
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        trial = Path(tmp)
        shutil.copytree(work / "trial/blake2", trial / "blake2")
        path = trial / "blake2/src/blake2.mkt"
        body = edit(path.read_text(encoding="utf-8"), "update",
                    "let take = 128 - offset;", "let take = 127 - offset;")
        path.write_text(body, encoding="utf-8")
        runtime.run(tool, trial, env, expected_failure="range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically")


def run(tool, compiler, work, env, args, before, after):
    compare_linked(before, after, work)
    runtime.run(tool, work / "trial", env)
    if args.controls:
        controls(tool, work, env, after)
    package = work / "adapter/blake2"
    extract(work / "trial/blake2", package)
    qualify_export(tool, package, env, goals=1168, cases=41, profile="makoto-linear/4",
                   capabilities=[], native=True, sanitize=args.sanitize)
    module = work / "module.json"
    with module.open("wb") as stream:
        subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                       check=True, cwd=work, env=env)
    subprocess.run([sys.executable, "-B", HERE / "compare.py", module,
                    work / "trial/blake2/src/blake2.mkt"], check=True, env=env)
