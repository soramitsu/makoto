"""Check the independent wire models and locate failures from deliberately false edits."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
THEOREMS = {
    "SignerBitmap": ("whole_bytes", "spare_bits", "count_seats", "quorum", "canonical_exact"),
    "AccountSelection": ("sameKey_iff", "found_iff", "selected_iff"),
    "Relay": ("zero_iff", "accepted_iff"),
    "CompactSignature": ("equivalent", "unique"),
    "CompactPeer": ("equivalent", "unique"),
    "BlockOption": ("one", "two", "truncated", "redundant", "equivalent"),
    "VersionDiagnostic": ("longer", "fits", "boundary", "header", "write_exact", "equivalent"),
    "HeaderEnd": ("no_match", "first_match", "equivalent", "digit_iff",
                  "full_header", "header_digit"),
    "SingleRow": ("names", "pair_exact", "hex_length", "lowercase", "json_length", "append_part", "write_exact",
                  "direct_exact", "packed_exact", "equivalent", "invalid_name", "refusal", "success"),
    "Nonce": ("four_digits", "fits_u32", "all_zero", "same_reader", "direct_exact",
              "same_option", "absent_exact", "present_exact", "zero_rejected"),
}
EDITS = [
    ("SignerBitmap", "&&& 1) = 1", "&&& 1) = 0", "count_seats"),
    ("SignerBitmap", "votes b used = n - (n - 1) / 3", "votes b used = n - n / 3", "canonical_exact"),
    ("SignerBitmap", ">>> (n % 8) = 0) ∧", ">>> (n % 8 + 1) = 0) ∧", "canonical_exact"),
    ("AccountSelection", "sameKey keys key first 32", "sameKey keys key first 31", "found_iff"),
    ("AccountSelection", "count * 32 ≤ len", "count * 32 < len", "selected_iff"),
    ("Relay", "accumulated data i ||| data i", "accumulated data i ^^^ data i", "zero_iff"),
    ("Relay", "accumulated kem 1088", "accumulated kem 1087", "accepted_iff"),
    ("CompactSignature", "len = 138 ∧ (data 0).val = 136", "len = 138 ∧ (data 0).val = 135", "equivalent"),
    ("VersionDiagnostic", "v.val, n + 13", "v.val, n + 12", "header"),
    ("VersionDiagnostic", "stop ≤ start + 130 ∧", "stop < start + 130 ∧", "equivalent"),
    ("CompactPeer", "(data (start + 10)).val = tag", "(data (start + 10)).val = tag + 1", "equivalent"),
    ("CompactPeer", "(data (start + 12)).val = 3", "(data (start + 12)).val = 4", "equivalent"),
    ("BlockOption", "else if len < 2 then False", "else if len ≤ 2 then False", "equivalent"),
    ("BlockOption", "then\n    len = 3 + ((data 1).val - 128)", "then\n    len = 3 + ((data 1).val - 127)", "equivalent"),
    ("BlockOption", "else if len < 3 ∨ (data 2).val = 0", "else if len < 3 ∨ (data 2).val = 1", "equivalent"),
    ("HeaderEnd", "e ≤ used ∧ clearPrefix d start (e - 4)",
     "e ≤ used ∧ clearPrefix d start (e - 3)", "equivalent"),
    ("HeaderEnd", "i < stop → ¬decimal d i", "i + 1 < stop → ¬decimal d i", "digit_iff"),
    ("SingleRow", "n = 95 ∨ n = 46", "n = 95 ∨ n = 45", "names"),
    ("SingleRow", "0123456789abcdef", "0123456789abcdeF", "pair_exact"),
    ("SingleRow", "out.drop (atPos + piece.length)", "out.drop (atPos + piece.length + 1)", "append_part"),
    ("SingleRow", "2 * kn > out.length", "2 * kn ≥ out.length", "direct_exact"),
    ("SingleRow", "next + 2 ≤ cap", "next + 1 ≤ cap", "packed_exact"),
    ("Nonce", "16777216", "16777215", "four_digits"),
    ("Nonce", "if next = stop", "if next ≤ stop", "present_exact"),
    ("Nonce", "if n = 0 then none else some n", "if n = 0 then some 0 else some n", "zero_rejected"),
]


def check(work, controls):
    env = dict(os.environ, LEAN_PATH=str(work))

    def lean(*args, source=None):
        return subprocess.run(["lean", "-DwarningAsError=true", *args], input=source,
                              cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    for module, names in THEOREMS.items():
        path = module + ".lean"
        shutil.copyfile(HERE / path, work / path)
        result = lean("-o", module + ".olean", path)
        if result.returncode:
            raise ValueError(result.stdout)
        subprocess.run(["leanchecker", module], cwd=work, env=env, check=True)
        queries = "".join(f"#print axioms {module}.{name}\n" for name in names)
        result = lean("--stdin", source=f"import {module}\n" + queries)
        if result.returncode:
            raise ValueError(result.stdout)
        for name in names:
            theorem = module + "." + name
            pattern = rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$"
            hits = re.findall(pattern, result.stdout, re.M)
            if len(hits) != 1 or set(hits[0].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"Unexpected assumptions for {theorem}\n{result.stdout}")
        print(result.stdout.strip(), flush=True)
    if not controls:
        return
    for module, before, after, theorem in EDITS:
        body = (work / (module + ".lean")).read_text()
        if body.count(before) != 1:
            raise ValueError(f"Review edit to {module} at {before!r}")
        changed = body.replace(before, after)
        (work / "Altered.lean").write_text(changed)
        result = lean("Altered.lean")
        start = changed.index("\ntheorem " + theorem + " ") + 1
        stop = changed.index("\n\n", start)
        first = changed[:start].count("\n") + 1
        last = changed[:stop].count("\n") + 1
        lines = re.findall(r"^Altered\.lean:(\d+):\d+: error:", result.stdout, re.M)
        if result.returncode != 1 or not any(first <= int(n) <= last for n in lines):
            raise ValueError(f"Expected rejection within {module}.{theorem}\n{result.stdout}")
        print(f"{before!r} changed to {after!r} broke {module}.{theorem}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", help="also reject changed definitions")
    with tempfile.TemporaryDirectory(prefix="makoto-wire-") as tmp:
        check(Path(tmp).resolve(), parser.parse_args().controls)
