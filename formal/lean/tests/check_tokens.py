"""Check authored input, including comments, strings, documentation, and scripts."""

import os
from pathlib import Path
import re


# Prefix the entries so the list itself can pass the same whole-token check.
entries = """
k_sorry k_axiom k_native_decide k_bv_decide k_unsafe k_partial
k_implemented_by k_extern k_opaque
""".split()
pattern = re.compile(r"\b(?:" + "|".join(item.removeprefix("k_") for item in entries) + r")\b")
root = Path(__file__).resolve().parents[1]

def check(path):
    source = path.read_text(encoding="utf-8")
    failures = []
    for line, contents in enumerate(source.splitlines(), 1):
        for match in pattern.finditer(contents):
            failures.append(f"{path.relative_to(root)}:{line}: forbidden token {match.group()}")
    return failures


errors = []
for directory, children, files in os.walk(root):
    children[:] = sorted(child for child in children if child not in {".lake", "__pycache__"})
    for filename in sorted(files):
        errors.extend(check(Path(directory) / filename))
if errors:
    raise SystemExit("\n".join(errors))
print("Source token check passed")
