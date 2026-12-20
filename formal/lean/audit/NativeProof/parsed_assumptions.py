"""Check ordered 0.1 source occurrences against parsed bodies, Core, Ukehi and the CLI.

Run under lake env after building the audit modules. Origin numbers encode
the input file and byte offset. They are independent of Core site numbers,
which restart at zero for every declaration.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from linked_goals import observer, prove_module
from mixed_receipt import release_compiler
import source_assumption_cases as cases


def fixtures():
    clean = re.sub(r"\bassume\b", "assert", cases.PROGRAM)
    programs = [cases.PROGRAM, clean, clean.replace(cases.AXIOM, cases.LEMMA), cases.FALSE_PROGRAM]
    programs.extend(cases.only(i) for i in range(len(cases.sites(cases.PROGRAM))))
    programs.extend(text for _, text in cases.POSITIONS + cases.CONTROLS)
    programs.extend(text for _, text, expected in cases.REGRESSIONS if expected is None)
    programs.extend(text for _, _, text, _, _ in cases.OTHER)
    # Exercise keyword boundaries, Unicode columns and identical propositions.
    programs.append(f"pub {cases.AXIOM}\nfn main() {{ /* 試験 assume false; */ "
                    "let assumed = true; assume assumed; assume assumed; }\n")
    for text in programs:
        yield {"src/main.mkt": text}
    # File order, module order, and order of implementations all differ.
    linked = {
        "src/main.mkt": "mod zed; mod alpha; fn main() { assume true; }",
        "src/zed.mkt": "pub fn second() { assume false; } pub fn first() { assume true; }",
        "src/zed.spec.mkt": "pub fn first(); pub fn second();",
        "src/zed.proof.mkt": "lemma unused() ensures true { assume false; }",
        "src/alpha.mkt": "pub fn third() { assume true; }",
    }
    yield linked
    yield {path: re.sub(r"assume (true|false);", "assert true;", text)
           for path, text in linked.items()}


def expected_tokens(files):
    """Check fixture bytes independently of the compiler's lexer.

    These programs have no strings or nested comments. Mask comments
    without moving the byte offsets of subsequent keywords.
    """
    words = re.compile(rb"\b(assume|" + cases.KEYWORD.encode() + rb")\b")
    for file, path in enumerate(sorted(files)):
        raw = files[path].encode()
        clean = re.sub(rb"/\*.*?\*/|//[^\n]*", lambda m: b" " * len(m[0]), raw, flags=re.S)
        if any(delim in clean for delim in (b'"', b'/*', b'*/')):
            raise ValueError("fixture requires a more general keyword scanner")
        for m in words.finditer(clean):
            yield m[0].decode(), [file, m.start(), m.end()]


def origin(loc):
    file, lo, hi = loc
    if not all(type(n) is int and 0 <= n < 2**32 for n in loc) or hi <= lo:
        raise ValueError("invalid source range")
    return file * 2**32 + lo


def declarations(files):
    """Pair spec declarations with bodies, keeping the first registration slot."""
    modules = ["main"]
    by_path = {f["path"]: f for f in files}
    for kind, *args in by_path["src/main.mkt"]["items"]:
        if kind == "module":
            modules.append(args[0])
    pending = {}
    items = []
    for module in modules:
        for suffix in (".spec.mkt", ".mkt", ".proof.mkt"):
            f = by_path.pop(f"src/{module}{suffix}", None)
            if f is None:
                continue
            if f["module"] != module:
                raise ValueError("module name differs from filename")
            for kind, *args in f["items"]:
                if kind in ("module", "other"):
                    items.append(("other", "", []))
                    continue
                name, body = args
                owner = f"{module}::{name}"
                if kind == "function" and body is None:
                    pending[owner] = len(items)
                elif kind == "function" and owner in pending:
                    items[pending.pop(owner)] = (kind, owner, body)
                    continue
                items.append((kind, owner, body))
    if pending or by_path:
        raise ValueError("unmatched declaration or source file")
    return items


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def flag(x):
    if type(x) is not bool:
        raise ValueError("expected a Boolean")
    return "true" if x else "false"


def render(node, sites, proof=False):
    """Only fixed constructors, booleans and range-checked numerals enter Lean."""
    def trees(xs, steps=proof):
        return lean_list(render(x, sites, steps) for x in xs)

    match node:
        case ["assume", loc]:
            sites.append(loc)
            return f"(.assume {origin(loc)})"
        case ["assertion", None]:
            return ".assertion" if proof else "(.assertion none)"
        case ["assertion", [universal, xs]]:
            q, body = flag(universal), trees(xs, True)
            return f"(.byBlock {q} {body})" if proof else f"(.assertion (some ({q}, {body})))"
        case ["binding" | "call" as tag] if proof:
            return "." + tag
        case ["branch", yes, no] if proof:
            return f"(.branch {trees(yes)} {trees(no)})"
        case ["cases", arms] if proof:
            return f"(.cases {lean_list(map(trees, arms))})"
        case ["block" | "operands" | "proof" as tag, xs] if not proof:
            return f"(.{tag} {trees(xs, tag == 'proof')})"
        case ["branch", cond, yes, no] if not proof:
            return f"(.branch {render(cond, sites)} {trees(yes)} {trees(no)})"
        case ["cases", scrutinee, arms] if not proof:
            return f"(.cases {render(scrutinee, sites)} {lean_list(map(trees, arms))})"
        case ["loop", cond, body] if not proof:
            return f"(.loop {render(cond, sites)} {trees(body)})"
        case ["shortCircuit", op, left, right] if not proof:
            return f"(.shortCircuit {flag(op)} {render(left, sites)} {render(right, sites)})"
        case _:
            raise ValueError(f"unrecognized syntax observation {node!r}")


def check(files, trace, cli):
    """Compare spans, owners, multiplicity and every field in traversal order."""
    paths = sorted(files)
    if [f["path"] for f in trace["files"]] != paths:
        raise ValueError("source file list changed")
    tokens = []
    for i, f in enumerate(trace["files"]):
        data = files[paths[i]].encode()
        for kind, loc in f["keywords"]:
            origin(loc)
            file, lo, hi = loc
            if file != i or hi > len(data) or data[lo:hi] != kind.encode():
                raise ValueError("keyword does not match the input bytes")
            tokens.append((kind, loc))

    if tokens != list(expected_tokens(files)):
        raise ValueError("lexer keyword inventory differs from the source bytes")

    syntax, lemmas, functions = [], [], []
    for i, (kind, owner, body) in enumerate(declarations(trace["files"])):
        sites = []
        if kind == "other":
            syntax.append(".other")
        elif kind == "axiomDecl":
            syntax.append(f"(.axiomDecl {origin(body)})")
            lemmas.append((kind, owner, [body]))
        elif kind in ("lemma", "function"):
            proof = kind == "lemma"
            terms = lean_list(render(x, sites, proof) for x in body)
            syntax.append(f"(.lemma {i} {terms})" if proof else f"(.function {terms})")
            (lemmas if proof else functions).append((kind, owner, sites))
        else:
            raise ValueError("unexpected declaration")

    entries, observed, marks, numbering, numbered = [], [], [], [], []
    for (kind, owner, sites), item in zip(lemmas + functions, trace["core"], strict=True):
        if item[:2] != [kind, owner]:
            raise ValueError("Core item order or owner differs")
        declared = kind == "axiomDecl"
        if declared:
            rows = [(None, item[2], item[3])]
        else:
            rows = item[2]
        for loc, (site, core_span, statement) in zip(sites, rows, strict=True):
            if core_span != loc:
                raise ValueError("parsed and Core spans differ")
            if not declared and (type(site) is not int or not 0 <= site < 2**32):
                raise ValueError("invalid Core site")
            key = cases.KEYWORD if declared else "assume"
            file, lo, hi = loc
            path = paths[file]
            raw = files[path].encode()
            if hi > len(raw):
                raise ValueError("site outside source")
            before = raw[:lo].decode()
            line = before.count("\n") + 1
            column = len(before.split("\n")[-1]) + 1
            marks.append((key, loc))
            entries.append({"kind": key, "id": owner if declared else f"{owner}#s{site}",
                            "range": loc, "span": f"{path}:{line}:{column}", "statement": statement})
            n = origin(core_span)
            if declared:
                observed.append(f"(.axiomDecl {n})")
                numbered.append(f"(.axiomDecl {n})")
            else:
                observed.append(f"(.assume {n})")
                numbering.append(f"({n}, {site})")
                numbered.append(f"(.assume {site})")

    # Visibility and attributes can precede a declaration keyword in the item span.
    marks.sort(key=lambda mark: mark[1])
    for (key, (file, lo, hi)), (token, (fid, start, end)) in zip(marks, tokens, strict=True):
        if key != token or file != fid or not lo <= start < end <= hi or (key == "assume" and lo != start):
            raise ValueError("lexer and parsed syntax disagree")
    if len(set(origin(loc) for _, loc in marks)) != len(marks) or len({e["id"] for e in entries}) != len(entries):
        raise ValueError("repeated source occurrence or ledger ID")
    if entries != trace["ledger"]:
        raise ValueError("ordered Core and Ukehi ledger entries differ")
    if cli != [{k: v for k, v in e.items() if k != "range"} for e in entries]:
        raise ValueError("ordered Ukehi and compiler audit entries differ")
    return tuple(map(lean_list, (syntax, observed, numbering, numbered)))


def controls(files, trace, cli):
    def reject(label, edit):
        data, report = deepcopy(trace), deepcopy(cli)
        edit(data, report)
        try:
            check(files, data, report)
        except ValueError:
            return
        raise ValueError(f"failed to reject {label}")

    def swap(xs):
        xs[1], xs[2] = xs[2], xs[1]

    reject("missing keyword", lambda t, _: t["files"][0]["keywords"].pop())
    reject("wrong local site", lambda t, _: t["core"][1][2][0].__setitem__(0, 123))
    reject("missing step", lambda t, _: t["files"][0]["items"][1][2].pop(0))
    reject("changed owner", lambda t, _: t["core"][1].__setitem__(1, "main::other"))
    reject("changed span", lambda t, _: t["core"][1][2][0][1].__setitem__(2, 100))
    reject("reordered Core", lambda t, _: swap(t["core"][1][2]))
    reject("reordered Ukehi ledger", lambda t, _: swap(t["ledger"]))
    reject("reordered compiler ledger", lambda _, r: swap(r))
    reject("duplicate ID", lambda _, r: r[1].update(id=r[2]["id"]))
    reject("changed statement", lambda _, r: r[1].update(statement="false"))
    print("Rejected ten changes to the token, parsed, Core, Ukehi and CLI observations.")


HEADER = """import audit.NativeProof.ParsedAssumptions
open NativeProof NativeProof.ParsedAssumptions NativeProof.SourceAssumptions
open NativeProof.AssumptionLedger NativeProof.SourceSites
namespace ObservedSources
"""

# The first program has a declaration followed by two occurrences of the
# same proposition at different offsets. Check the differences in Lean too.
CONTROLS = """
def swapFirstSites : List Entry → List Entry
  | a :: b :: c :: rest => a :: c :: b :: rest
  | xs => xs

theorem detectsSwap : inventory parsed0 ≠ swapFirstSites ledger0 := by
  intro h
  cases h

theorem detectsMissing : inventory parsed0 ≠ ledger0.tail := by
  intro h
  cases h

theorem detectsRenumber :
    allEntries (coreLemmas (fun n => number0 n + 1) (parsed0.map project))
      (coreFns (fun n => number0 n + 1) (parsed0.map project)) ≠
      ledger0.map (number number0) := by
  rw [ledger_exact]
  intro h
  cases h

run_cmd
  checkNativeProofAxioms `ObservedSources.detectsSwap
  checkNativeProofAxioms `ObservedSources.detectsMissing
  checkNativeProofAxioms `ObservedSources.detectsRenumber
end ObservedSources
"""


def theorem(i, empty, declarations, entries, numbering, numbered):
    return f"""
def parsed{i} : List Decl := {declarations}
def ledger{i} : List Entry := {entries}
def sites{i} : List (Nat × Nat) := {numbering}
def number{i} (n : Nat) := (sites{i}.lookup n).getD 4294967296
theorem ordered{i} :
    allEntries (coreLemmas id (parsed{i}.map project)) (coreFns id (parsed{i}.map project)) =
      ledger{i} := by
  rw [exact_entries, projection_exact]
  rfl
theorem numbered{i} :
    allEntries (coreLemmas number{i} (parsed{i}.map project))
      (coreFns number{i} (parsed{i}.map project)) = {numbered} := by
  rw [ledger_exact]
  rfl
theorem decision{i} :
    gate (coreLemmas number{i} (parsed{i}.map project)) []
      (coreFns number{i} (parsed{i}.map project)) = {flag(empty)} := by
  rw [gate_exact _ _ _ (by simp)]
  rfl
run_cmd
  checkNativeProofAxioms `ObservedSources.ordered{i}
  checkNativeProofAxioms `ObservedSources.numbered{i}
  checkNativeProofAxioms `ObservedSources.decision{i}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, help="matching release compiler (default: current Cargo build)")
    parser.add_argument("--lean-output", type=Path, help="save the checked ObservedSources.lean for replay")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-parsed-ledger-") as tmp:
        work = Path(tmp).resolve()
        compiler = shutil.copy2((args.kamotsu or release_compiler()).resolve(strict=True), work / "kamotsu")
        observe = observer(work, Path(__file__).with_suffix(".rs").resolve(), False,
                           extra_crates=("makoto_syntax", "makoto_core", "makoto_base", "serde_json"))
        package = cases.Package(compiler, work / "pkg")
        proofs = []
        count = clean = 0
        for i, files in enumerate(fixtures()):
            trace = json.loads(subprocess.check_output([observe], input=json.dumps(list(files.items())), text=True))
            package.write(files["src/main.mkt"])
            for path, text in files.items():
                if path != "src/main.mkt":
                    (package.root / path).write_text(text)
            expected = list(expected_tokens(files))
            cli = package.ledger(int(bool(expected)))
            proof = check(files, trace, cli)
            if i == 0:
                controls(files, trace, cli)
            count += len(cli)
            clean += not cli
            proofs.append(theorem(i, not expected, *proof))
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
        prove_module(work, "ObservedSources", HEADER, "".join(proofs) + CONTROLS, env)
        if args.lean_output:
            shutil.copyfile(work / "ObservedSources.lean", args.lean_output)
        print(f"Replayed {len(proofs)} parsed packages with {count} ordered entries and {clean} empty ledgers.")
        print("Lean distinguished a reordered pair, a missing declaration and changed site numbering.")


if __name__ == "__main__":
    main()
