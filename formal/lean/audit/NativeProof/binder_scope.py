"""Lift the Ukehi printer's identifier lookup and collision-loop behavior."""

import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/term.rs"
OUTPUT = HERE / "BinderSource.lean"
COLLISION = "while self.scope.iter().any(|(_, active)| *active == name)"


def extract(source):
    body = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", source))
    split = body.split("letmutname=wanted;")
    if len(split) != 2:
        raise ValueError("unsupported binder selection")
    match = re.match(
        r'(while|if)self\.scope\.iter\(\)\.any\(\|\(_,active\)\|\*active==name\)\{'
        r'name=format!\("z\{\}",self.next_z\);self.next_z\+=1;\}name\}'
        r'pubfnopen\(&mutself,b:&Bv\)->String\{letname=self.choose\(b\);'
        r'self.scope.push\(\(b.id,name.clone\(\)\)\);name\}'
        r'pubfnclose\(&mutself,n:usize\)\{letkeep=self.scope.len\(\).saturating_sub\(n\);'
        r'self.scope.truncate\(keep\);\}'
        r'fnlookup\(&self,id:Bid\)->Result<&str,PrintError>\{self.scope.iter\(\).rev\(\)'
        r'.find\(\|\(b,_\)\|\*b==id\).map\(\|\(_,n\)\|n.as_str\(\)\)'
        r'.ok_or_else\(\|\|PrintError\(format!\("unboundvariable#\{id\}"\)\)\)\}', split[1]
    )
    if not match:
        raise ValueError("unsupported scope update or lookup")
    again = str(match[1] == "while").lower()
    return ("namespace NativeProof.BinderScope\n\n"
            f"def recheckFallback : Bool := {again}\n\nend NativeProof.BinderScope\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    expected = extract(source)
    if args.write:
        OUTPUT.write_text(expected)
    elif expected != OUTPUT.read_text():
        raise SystemExit("BinderSource.lean differs from the Ukehi printer")
    if args.mutations:
        cases = [(COLLISION, COLLISION.replace("while", "if"), "BinderScope")]
        check_mutations(source, extract, OUTPUT.name, ["BinderSource", "BinderScope"], cases)


if __name__ == "__main__":
    main()
