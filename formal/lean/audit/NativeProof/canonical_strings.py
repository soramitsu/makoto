"""Compile the canonical Rust string writer and check every Unicode scalar value."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from evidence_decoder import ROOT, block, source_writer

HERE = Path(__file__).resolve().parent
TARGET = HERE / "CanonicalStringSource.lean"
SIGNATURE = "fn write_string(out: &mut String, s: &str) {"
SCALARS = 0x110000 - 0x800
HARNESS = r"""
fn main() {
    let mut count = 0;
    let mut out = String::new();
    let mut input = String::new();
    for n in 0..=0x10ffff {
        let Some(c) = char::from_u32(n) else { continue };
        input.clear();
        input.push(c);
        out.clear();
        out.push_str("seed");
        write_string(&mut out, &input);
        let fragment = out.strip_prefix("seed\"").and_then(|s| s.strip_suffix('"'))
                          .expect("writer changed prior output or delimiters");
        if matches!(n, 0..32 | 34 | 92) {
            print!("{n} ");
            for b in fragment.as_bytes() { print!("{b:02x}"); }
            println!();
        } else if fragment != input {
            eprintln!("unexpected spelling of ordinary U+{n:04x}");
            std::process::exit(1);
        }
        count += 1;
    }
    println!("count {count}");
}
"""

def observed(source, directory):
    code = directory / "writer.rs"
    binary = directory / "writer"
    code.write_text(block(source, SIGNATURE) + "\n" + HARNESS)
    subprocess.run(["rustc", "--edition=2021", "-O", code, "-o", binary], check=True)
    output = subprocess.run([binary], check=False, capture_output=True, text=True)
    if output.returncode:
        raise ValueError(output.stderr.rstrip() or "writer rejected a Unicode scalar")
    lines = output.stdout.splitlines()
    if lines[-1] != f"count {SCALARS}":
        raise ValueError("incomplete Unicode traversal")
    values = [(int(n), bytes.fromhex(v).decode("ascii")) for n, v in (row.split(" ") for row in lines[:-1])]
    if [n for n, _ in values] != [*range(32), 34, 92]:
        raise ValueError("incomplete table of escaped scalars")
    return "\n".join(["-- Generated from the compiled canonical string writer by canonical_strings.py.",
        "namespace NativeProof.CanonicalStringSource", "", "def fragment (c : Char) : String :=",
        "  match c.toNat with", *[f"  | {n} => {json.dumps(v)}" for n, v in values],
        "  | _ => String.singleton c", "", "end NativeProof.CanonicalStringSource", ""])

MUTATIONS = [
    (r"""'\t' => out.push_str("\\t")""", r"""'\t' => out.push_str("\\n")"""),
    (r'\u{:04x}', r'\u{:04X}'),
    ("(c as u32) < 0x20", "(c as u32) <= 0x20"),
]

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    args.add_argument("--mutations", action="store_true")
    options = args.parse_args()
    source_writer()
    src = (ROOT / "crates/makoto-base/src/canon.rs").read_text()
    with tempfile.TemporaryDirectory(prefix="makoto-unicode-writer-") as tmp:
        directory = Path(tmp)
        good = observed(src, directory)
        if options.write:
            TARGET.write_text(good)
        elif TARGET.read_text() != good:
            raise ValueError("compiled string writer disagrees with the audited alphabet")
        if options.mutations:
            for old, new in MUTATIONS:
                if src.count(old) != 1:
                    raise ValueError(f"expected one string-writer mutation site: {old}")
                try:
                    different = observed(src.replace(old, new), directory) != good
                except ValueError:
                    different = True
                if not different:
                    raise ValueError(f"unobserved string-writer change: {new}")
    print(f"Checked all {SCALARS:,} Unicode scalar values with the compiled Rust writer.")

if __name__ == "__main__":
    main()
