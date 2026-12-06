"""Extract immediate unsupported heads and compare state-free left prefixes with the signed observer."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "DirectConstructorRefusalSource.lean"
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"
TERM = ROOT / "crates/ukehi/src/term.rs"
# Pins the visit guard, hypothesis equality special case, ordered children, short exits,
# and all application guards. Source changes need review before regenerating this fragment.
SHAPE = '292adaa2145c347d48ecbc17a65568d7526f7fc65f214f79ae378d3ea4c7870e'

def normalized(text):
    return " ".join(re.sub(r"//[^\n]*", "", text).split())


def extract(source, terms):
    src = source.split("    fn visit(&mut self", 1)[1].split("    fn binary(&mut self", 1)[0]
    enum = terms.split("pub enum Term {")[1].split("\n}")[0]
    tags = set(re.findall(r"^    ([A-Z][A-Za-z]+)(?=\s*[({,])", enum, re.M))
    arms = src.split("        let child = depth + 1;\n        match t {\n")[1]
    groups = re.split(r"(?m)^            (?=Term::|_ =>)", arms)
    groups = [g for g in groups if g.strip()]
    handled, stopped = set(), set()
    for group in groups:
        lhs, rhs = group.split("=>", 1)
        # Guard patterns contain nested constant heads. The constructor is the
        # initial Term alternative, with any additional alternatives before 'if'.
        patterns = lhs.split("if matches!")[0]
        variants = set(re.findall(r"Term::([A-Za-z]+)", patterns))
        if lhs.startswith("_ "):
            if not normalized(rhs).startswith('unsupported("unsupported logic term"),'):
                raise ValueError("changed fallback")
            stopped |= tags - handled
        else:
            handled |= variants
            if re.match(r'^\s*\{?\s*unsupported\(', rhs) and variants != {"App"}:
                stopped |= variants
    if len(tags) != 31 or not stopped <= tags or "App" in stopped:
        raise ValueError("unexpected Ukehi visitor")
    if hashlib.sha256(normalized(src).encode()).hexdigest() != SHAPE:
        raise ValueError("changed visitation, guard, or rejection priority")
    return \
        "-- Generated from Lowering::term and the Ukehi term enum.\n" \
        "namespace NativeProof.DirectConstructorRefusalSource\n" \
        f"def stops : List String := [{','.join(json.dumps(x) for x in sorted(stopped))}]\n" \
        "end NativeProof.DirectConstructorRefusalSource\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    lower, terms = LOWER.read_text(), TERM.read_text()
    baseline = extract(lower, terms)
    if args.write:
        SOURCE.write_text(baseline)
    elif SOURCE.read_text() != baseline:
        raise ValueError("stale refusal source")
    if args.mutations:
        bad = [
            ('unsupported("unsupported nested quantifier")', 'Err(TYPE.into())'),
            ("let a = self.term(left, child)?;", "let a = self.term(right, child)?;"),
            ("let value = self.term(value, child)?;", "let value = self.term(body, child)?;"),
            ("self.terms > MAX_TERMS", "self.terms >= MAX_TERMS"),
            ("let left = self.term(left, 1)?;", "let left = self.term(right, 1)?;"),
            ('Term::Const("decide" | "Makoto.toBool")', 'Term::Const("decide")'),
        ]
        for old, new in bad:
            if lower.count(old) != 1:
                raise ValueError(f"ambiguous control {old}")
            try:
                changed = extract(lower.replace(old, new), terms)
            except ValueError:
                continue
            if changed == baseline:
                raise ValueError(f"unexpected survivor: {old}")
        print(f"{len(bad)} changed Rust refusal/visit decisions distinguished")

    if args.inventory:
        with tempfile.TemporaryDirectory(prefix="makoto-direct-refusals-") as tmp:
            directory = Path(tmp)
            cases = directory / "premises.jsonl"
            with cases.open("w") as out:
                for g in json.loads(args.inventory.read_bytes()):
                    out.write(json.dumps([True, g["claim"]], separators=(",", ":"))+"\n")
                    for t, keep in zip(g["premises"], g["supportedPremises"], strict=True):
                        out.write(json.dumps([keep, t], separators=(",", ":"))+"\n")
            driver = directory / "CheckRefusals.lean"
            driver.write_bytes((HERE/"direct_constructor_refusal.lean.in").read_bytes())
            cmd = ["lean", "-DwarningAsError=true", "--run", str(driver), str(cases)]
            subprocess.run(cmd, cwd=HERE.parents[1], check=True)
            if args.mutations:
                cases.write_text(json.dumps([True, ["Forall", [0, ["Fixed", "x"]], ["Int"], ["True"]]])+"\n")
                bad_result = subprocess.run(cmd, cwd=HERE.parents[1], capture_output=True, text=True)
                if bad_result.returncode == 0 or "retained input" not in bad_result.stderr:
                    raise ValueError("retained quantifier mutation survived")


if __name__ == "__main__":
    main()
