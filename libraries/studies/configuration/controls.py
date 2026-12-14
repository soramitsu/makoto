"""Check the exact open proof IDs after changing a single TOML expression."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

PATHS = "field_paths_and_absolute_source_spans"
INLINE = "sibling_keys_in_inline_tables"
ROWS = "namespaces_and_array_tables"

# Item, expected statement suffixes, original text and replacement.
CONTROLS = [
    ("apply_revision", ("s20.postcondition.1",), "if change == 4 { 0u16 }", "if change == 4 { 1u16 }"),
    ("apply_revision", ("s20.postcondition.1",), "if change == 2 { 2u8 }", "if change == 2 { 3u8 }"),
    ("read_next", ("s46.postcondition.4", "s46.postcondition.5"), "c.ok = true;", "c.ok = false;"),
    ("read_assignment", ("s51.postcondition.5",), "array_table: c.array_table || link.end != 0,",
     "array_table: c.array_table || link.end == 0,"),
    (PATHS, ("s13.assert.1",), "header.value.start == 2", "header.value.start == 0"),
    (PATHS, ("s22.assert.1",), "member.path[6] == 105", "member.path[6] == 104"),
    (INLINE, ("s5.assert.1",), "values != None", "values == None"),
    (INLINE, ("s11.assert.1",), "duplicate == None", "duplicate != None"),
    (INLINE, ("s17.assert.1",), "incomplete == None", "incomplete != None"),
    (INLINE, ("s23.assert.1",), "same == None", "same != None"),
    (ROWS, ("s3.assert.1",), "assert repeated_ok;", "assert !repeated_ok;"),
    (ROWS, ("s11.assert.1",), "assert implied_ok;", "assert !implied_ok;"),
    (ROWS, ("s23.assert.1",), "assert !sealed_ok;", "assert sealed_ok;"),
    (ROWS, ("s31.assert.1",), "assert !inline_ok;", "assert inline_ok;"),
]


def edit(source, item, before, after):
    start = source.index("fn " + item + "(")
    end = source.index("\n}", start)
    if source.count(before, start, end) != 1:
        raise ValueError(f"Expected one occurrence of {before!r} in {item}")
    return source[:start] + source[start:end].replace(before, after) + source[end:]


def outcomes(rows, exit_code, expected):
    obligations = [r for r in rows if r["kind"] == "obligation"]
    ids = [r["id"] for r in obligations]
    opened = [r["id"] for r in obligations if r["status"] == "open"]
    codes = [r["code"] for r in rows if r["kind"] == "diagnostic"]
    if (not ids or len(set(ids)) != len(ids)
            or any(r["status"] not in ("proved", "open") for r in obligations)
            or opened != expected or codes != ["K0201"] * len(expected)
            or exit_code < 0 or bool(exit_code) != bool(expected)):
        raise ValueError(f"Expected {expected}, got {opened} and diagnostics {codes} (exit {exit_code})")
    return ids


def run(program, sources, env):
    with tempfile.TemporaryDirectory(prefix="toml-controls-") as tmp:
        root = Path(tmp)
        for name in ("norito", "sha2", "simdutf8", "toml", "iroha_config_base"):
            shutil.copytree(sources / name, root / name,
                            ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        reader = root / "toml/src/toml_reader.mkt"
        original = reader.read_text(encoding="utf-8")
        positives = {}

        def prove(item, source, expected):
            reader.write_text(source, encoding="utf-8")
            proc = subprocess.run(
                [program, "--message-format", "json", "--package", "iroha_config_base",
                 "prove", "--native-proofs", "--item", "toml_reader::" + item],
                cwd=root, env=env, capture_output=True, text=True)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            return outcomes(rows, proc.returncode, expected)

        for item, suffixes, before, after in CONTROLS:
            if item not in positives:
                positives[item] = prove(item, original, [])
            expected = [f"toml_reader::{item}#{suffix}" for suffix in suffixes]
            changed = edit(original, item, before, after)
            if prove(item, changed, expected) != positives[item]:
                raise ValueError(f"Changed proof inventory in {item} after replacing {before!r}")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)
        print(f"{len(positives)} original items and {len(CONTROLS)} controls passed.", flush=True)

        # Keep new examples out of the catalog inventory. This probe crosses
        # the old two-component limit in all four calls to array().
        deep = "shared_deep_prefixes"
        source = original + "\n" + Path(__file__).with_name("deep_keys.mkt").read_text(encoding="utf-8")
        ids = [f"toml_reader::{deep}#s{step}.assert.1" for step in (5, 11, 17, 23)]
        if prove(deep, source, []) != ids:
            raise ValueError("Changed inventory in the deep inline key probe")
        changed = edit(source, deep, "assert duplicate == None;", "assert duplicate != None;")
        if prove(deep, changed, [ids[1]]) != ids:
            raise ValueError("Changing the duplicate claim changed the deep inline key inventory")
        print("All four deep inline key assertions passed. The false duplicate claim was refused.")
