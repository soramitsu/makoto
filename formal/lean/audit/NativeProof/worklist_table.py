"""Reproduce the observed Boolean transfer table using the actual Rust methods."""

import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
GENERATED = HERE / "WorklistTable.lean"


def extract(source, signature):
    # Refuse all operations outside the supported local, total source subset.
    # Types further restrict IDs to the supplied ports, reads/writes to indexed
    # known values, and both queues to appends. No code may observe either queue.
    if source.count(signature) != 1:
        raise ValueError(f"expected a unique method {signature}")
    offset = source.index(signature) + len(signature)
    depth = 1
    body = []
    for token in re.finditer(
        r"//[^\n]*|\s+|[A-Za-z_]\w*|::|\.\.|=>|==|!=|&&|\|\||.", source[offset:]
    ):
        word = token.group()
        if word.isspace() or word.startswith("//"):
            continue
        if word == "{":
            depth += 1
        elif word == "}":
            depth -= 1
            if depth == 0:
                break
        body.append(word)
    if depth != 0:
        raise ValueError("unclosed method body")
    # Include only the pure local expressions/control flow available to the
    # production methods. In particular there are no invocation paths via a
    # module, macros other than matches!, globals, allocation, or unchecked Rust.
    allowed = set(
        """if let Some None self known id value return true false changed push result match
        formulas Formula Constant Nonnegative Not And Or Iff a b decisive matches left right equal
        is_some assign splits push_back _ :: .. => == != && || ( ) [ ] { } . , ; = ! |""".split()  # noqa: SIM905
    )
    if set(body) - allowed:
        raise ValueError(f"unsupported Rust operations: {sorted(set(body) - allowed)}")
    # The methods can read the current gate and the indexed port store.
    # The assign operation itself has no callee and can never recurse.
    for i, word in enumerate(body):
        if word == "assign" and signature.startswith("fn assign("):
            raise ValueError("recursive port assignment")
        if word == "formulas" and body[i : i + 4] != ["formulas", "[", "id", "]"]:
            raise ValueError("formula access outside the active gate")
        if word == "self" and body[i + 1 : i + 3] not in (
            [".", name] for name in ("known", "assign", "splits", "changed")
        ):
            raise ValueError("unsupported state access")
    return source[offset : offset + token.start()]


def split_source(source):
    # Bind the local clone, ordered fork insertions and both calls to assign.
    # The other part of the traversal decides when to fork. Unknown syntax
    # here must be examined before expanding the capability harness.
    signature = "let mut other = case.clone();"
    if source.count(signature) != 1:
        raise ValueError("expected one Boolean branch fork")
    start = source.index(signature)
    body = source[start : source.index("break;", start)]
    syntax = re.compile(
        r"let\s+mut\s+other\s*=\s*case\.clone\(\);\s*"
        r"other\.assign\(a,\s*!?first\);\s*cases\.push\(other\);\s*"
        r"case\.assign\(a,\s*!?first\);\s*"
    )
    if not syntax.fullmatch(body):
        raise ValueError("unsupported operations in Boolean fork")
    return (
        "fn fork(mut case: Case, a: Id, first: bool) -> (Case, Case) {"
        + "let mut cases = Vec::new();"
        + body
        + "(case, cases.pop().unwrap())}"
    )


def compile_table(directory, methods, fork):
    path = directory / "methods.rs"
    path.write_text("impl Case {\n" + methods + "\n}\n" + fork)
    binary = directory / "ports"
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "-Dwarnings",
            str(HERE / "worklist_ports.rs"),
            "-o",
            str(binary),
        ],
        env={**os.environ, "MAKOTO_WORKLIST_METHODS": str(path)},
        check=True,
    )
    values = [
        json.loads(line) for line in subprocess.check_output([binary], text=True).splitlines()
    ]
    splits = values.pop()
    if len(splits) != 6 or any(type(v) != int or not 0 <= v <= 8 for v in splits):
        raise ValueError("unexpected fork table")
    if len(values) != 30 or any(
        len(row) != 27 or any(type(v) != int or not 0 <= v <= 27 for v in row) for row in values
    ):
        raise ValueError("unexpected gate table")
    return values, splits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update the checked Lean table")
    args = parser.parse_args()
    source = LOWER.read_text()
    assign = "fn assign(&mut self, id: Id, value: bool) -> bool {"
    propagate = "fn propagate(&mut self, id: Id, formulas: &[Formula]) -> bool {"
    methods = (
        assign
        + extract(source, assign)
        + "}\n"
        + propagate.replace("&[Formula]", "&Formulas")
        + extract(source, propagate)
        + "}"
    )
    with tempfile.TemporaryDirectory(prefix="makoto-worklist-") as tmp:
        directory = Path(tmp)
        fork = split_source(source)
        values, splits = compile_table(directory, methods, fork)
        # The Lean audit demonstrates the exact resulting counterexamples.
        wrong_not, _ = compile_table(
            directory, methods.replace("self.assign(a, !value)", "self.assign(a, value)"), fork
        )
        wrong_iff, _ = compile_table(
            directory,
            methods.replace("self.assign(id, left == right)", "self.assign(id, left != right)"),
            fork,
        )
        _, lost_fork = compile_table(
            directory, methods, fork.replace("other.assign(a, !first)", "other.assign(a, first)")
        )
    header = "-- Generated from Case::assign and Case::propagate by worklist_table.py.\nnamespace NativeProof.Worklist\n\n"
    entries = ",\n".join("  #[" + ", ".join(map(str, row)) + "]" for row in values)
    # The negative controls use three distinct ports and complete the unknown
    # operand or result from otherwise consistent incomplete Boolean assignments.
    result = (
        header
        + "def transfers : Array (Array Nat) := #[\n"
        + entries
        + "\n]\n\n"
        + "def forks : Array Nat := #["
        + ", ".join(map(str, splits))
        + "]\n"
        + f"def duplicatedFork : Nat := {lost_fork[0]}\n"
        + f"def flippedNegation : Nat := {wrong_not[2 * 5 + 4][2]}\n"
        + f"def flippedEquivalence : Nat := {wrong_iff[5 * 5 + 4][12]}\n\nend NativeProof.Worklist\n"
    )
    if args.write:
        GENERATED.write_text(result)
    elif GENERATED.read_text() != result:
        raise SystemExit(
            "Rust propagation transfer changed; regenerate and prove WorklistTable.lean"
        )
    print("Matched 810 local Rust states, six forks and three mutated counterexamples.")


if __name__ == "__main__":
    main()
