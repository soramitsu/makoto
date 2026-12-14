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
    require(original.items() <= current.items() and prior <= proved
            and proved.intersection(original) - prior == gained,
            "Review changed BLAKE2 coverage or reopened IDs")
    # All original statements, test vectors and assertions must remain verbatim.
    old = (work / "prior/blake2/src/blake2.mkt").read_text(encoding="utf-8").splitlines()
    new = (work / "trial/blake2/src/blake2.mkt").read_text(encoding="utf-8").splitlines()
    index = 0
    for line in new:
        if index < len(old) and old[index] == line:
            index += 1
        else:
            require(line.strip().startswith("invariant "), f"Unexpected implementation edit: {line!r}")
    require(index == len(old) and len(new) == len(old) + 9, "Review BLAKE2 proof annotations")
    print(f"Linked BLAKE2 replayed {len(prior)}/{len(before)} before and {len(proved)}/{len(after)} after. "
          "All seven gains confirmed. "
          "Twenty test assertions remain open.", flush=True)


def extract(source, dest):
    """Add a checked output-buffer API for the three fixed-array results."""
    body = (source / "src/blake2.mkt").read_text(encoding="utf-8")
    spec = (source / "src/blake2.spec.mkt").read_text(encoding="utf-8")
    require([name for name, _ in runtime.TEST.findall(body)] == TESTS, "Review the BLAKE2 test inventory")
    body = runtime.TEST.sub("", body)
    require("#[test]" not in body and body.count("pub fn ") == 13,
            "Review the BLAKE2 implementation inventory")
    for name, arg, ty, size in [("finish", "s", "Stream", 32),
                                ("finish512", "s", "Stream512", 64),
                                ("blake2s256", "data", "[u8]", 32)]:
        signature = f"pub fn {name}({arg}: &{ty}) -> [u8; {size}]"
        require(body.count(signature + " {") == spec.count(signature + ";") == 1,
                f"Review {name} declaration and contract")
        body = body.replace(signature, signature.removeprefix("pub "))
        adapter = f"pub fn {name}_into({arg}: &{ty}, out: &mut [u8]) -> bool"
        spec = spec.replace(signature + ";", f"""{adapter}
    ensures result == (out.len() == {size})
    ensures !result ==> out == old(out);""")
        body += f"""
{adapter} {{
    if out.len() != {size} {{ return false; }}
    let digest = {name}(&{arg});
    let mut i: usize = 0;
    while i < {size}
        decreases {size} - i
    {{
        out[i] = digest[i];
        i += 1;
    }}
    true
}}
"""
    # Keep the linked examples. Place each adapter's vectors beside its
    # streaming API so the isolated release keeps its original example IDs.
    extra = (HERE / "paired.mkt.in").read_text(encoding="utf-8")
    split = extra.index("example finish512_into")
    start = spec.index("example start512()")
    require(spec.count("example ") == 20 and extra.count("example ") == 6,
            "Review the BLAKE2 example inventory")
    spec = spec[:start].rstrip() + "\n" + extra[:split] + spec[start:] + extra[split:]
    (dest / "src").mkdir(parents=True)
    shutil.copyfile(HERE / "Kamotsu.toml.in", dest / "Kamotsu.toml")
    (dest / "src/blake2.mkt").write_text(body, encoding="utf-8")
    (dest / "src/blake2.spec.mkt").write_text(spec, encoding="utf-8")


def controls(tool, work, env, inventory):
    """Reject each false edit in an independent copy of the full linked source."""
    item = "blake2::update"
    ids = [key for key in inventory if key.startswith(item + "#")]
    for before, after, suffixes in [
        ("> u64::MAX - s.bytes", ">= u64::MAX - s.bytes", ["s15.postcondition.1"]),
        ("s.bytes += 1;", "s.bytes += 2;", ["s17.invariant_preserved.2", "s41.overflow.1"]),
        ("s.bytes += count as u64;", "s.bytes += end as u64;",
         ["s46.invariant_preserved.2", "s64.overflow.1"]),
    ]:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            trial = Path(tmp)
            for name in ("blake2", "harness"):
                shutil.copytree(work / "trial" / name, trial / name,
                                ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            path = trial / "blake2/src/blake2.mkt"
            changed = edit(path.read_text(encoding="utf-8"), "update", before, after)
            path.write_text(changed, encoding="utf-8")
            proc = subprocess.run([tool, "--message-format", "json", "prove",
                                   "--native-proofs", "--item", item],
                                  cwd=trial / "harness", env=env, capture_output=True, text=True)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            expected = [item + "#" + suffix for suffix in suffixes]
            require(outcomes(rows, proc.returncode, expected) == ids, "Changed update inventory")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)


def run(tool, compiler, work, env, args, before, after):
    compare_linked(before, after, work)
    runtime.run(tool, work / "trial", env)
    if args.controls:
        controls(tool, work, env, after)
    package = work / "adapter/blake2"
    extract(work / "trial/blake2", package)
    qualify_export(tool, package, env, goals=532, cases=26, profile="makoto-linear/4",
                   capabilities=[], native=True, sanitize=args.sanitize)
    module = work / "module.json"
    with module.open("wb") as stream:
        subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                       check=True, cwd=work, env=env)
    subprocess.run([sys.executable, "-B", HERE / "compare.py", module,
                    work / "trial/blake2/src/blake2.mkt"], check=True, env=env)
