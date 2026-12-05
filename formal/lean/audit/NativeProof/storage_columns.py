"""Extract the row storage, binder allocation and certificate column order."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUTPUT = HERE / "StorageColumnsSource.lean"
SLICES = [
    ("    fn constant(", "    fn hypothesis(", "c469ccb44af7af52afb07bc458589bd17a7a1f0fa09a29883fce224a4e3de706"),
    ("fn scale(", "// Give v and -v", "af8e48ade2150cdc239300aac9a5c90fd3457d2d1768103e4134ae739b607e9f"),
    ("    fn rows(", "\n}\n", "c89fe4cd5b681f7f7875902b7bf580445cea0444f3013bfadde7a33d75bf052a"),
    ("    let columns: Vec<_> = std::iter::once(0)", "    #[cfg(test)]\n    if let Some(roots)",
     "5a423d0421f9b48f5e317ac434f99242579b91555f42bb0cc7c166a35745b668"),
]
RULES = [
    ("let mut row = vec![0; self.width]", "let mut row = vec![1; self.width]", "clearTail"),
    ("let column = self.columns.len() + 1", "let column = self.columns.len() + 2", "nextSlot"),
    ("row[column] = 1", "row[0] = 1", "writeBasis"),
    ("if *coefficient < 0 { -1 } else { 0 }", "if *coefficient <= 0 { -1 } else { 0 }", "strictSign"),
    ("ctx.columns.values().map(|(c, _)| *c)", "ctx.columns.keys().copied()", "storedOrder"),
]


def extract(source):
    fragments = []
    for start, end, _ in SLICES:
        i = source.index(start)
        fragments.append(source[i:source.index(end, i)])
    lines = ["-- Generated from the native lowering's row and layout operations.", "namespace NativeProof.StorageColumns", ""]
    for before, after, key in RULES:
        if sum(part.count(before) + part.count(after) for part in fragments) != 1:
            raise ValueError(f"unsupported column rule {key}")
        flag = any(before in part for part in fragments)
        lines.append(f"def {key} : Bool := {str(flag).lower()}")
        fragments = [part.replace(after, before) for part in fragments]
    if [hashlib.sha256(part.encode()).hexdigest() for part in fragments] != [digest for _, _, digest in SLICES]:
        raise ValueError("review changed storage or row construction")
    return "\n".join([*lines, "", "end NativeProof.StorageColumns", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    result = extract(source)
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise ValueError("stale audited column operations")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["StorageColumnsSource", "StorageColumns"],
                        [(a, b, "StorageColumns") for a, b, _ in RULES])


if __name__ == "__main__":
    main()
