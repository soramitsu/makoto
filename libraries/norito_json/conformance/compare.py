#!/opt/homebrew/bin/python3.12
"""Differential run of norito_json against an independent Python reading of the Rust.

    $K --package conformance/driver build
    /opt/homebrew/bin/python3.12 -I -B conformance/compare.py [--mutations N]

The oracle is a re-implementation (norito_ref.py, written from Iroha 8ad73c5c), not the
Rust itself: nothing here runs Rust. Four parts, all of which must hold:
  1 the library and the reference give the same answer for every text of corpus.py, and
    for a refused one the same error text, byte for byte (`format_err_debug`, which holds
    the error's Display and its Debug, so also its class, byte, line and column);
  2 the references for 8ad73c5c and db4e1e46 accept the same texts;
  3 the corpus reaches every error class in EXPECTED;
  4 each deliberately wrong reference in WRONG is reported by part 1's comparison.
"""

import argparse
import collections
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "driver", "target", "debug", "norito_json_driver")


def load(name, edit=None):
    """The module `name`, with `edit` = (old, new) applied to its source."""
    path = os.path.join(HERE, name + ".py")
    with open(path, encoding="utf-8") as f:
        source = f.read()
    if edit is not None:
        pairs = [edit] if isinstance(edit[0], str) else zip(*edit)
        for old, new in pairs:
            if source.count(old) != 1:
                raise SystemExit(f"{name}: the edit {old!r} matches {source.count(old)} times")
            source = source.replace(old, new)
    spec = importlib.util.spec_from_loader(name + "_loaded", loader=None)
    module = importlib.util.module_from_spec(spec)
    module.__file__ = path
    exec(compile(source, path, "exec"), module.__dict__)
    return module


def run_library(cases):
    records = bytearray()
    for _, root, text in cases:
        records += bytes([root]) + len(text).to_bytes(3, "big") + text
    done = subprocess.run([BINARY], input=bytes(records), stdout=subprocess.PIPE, check=False)
    lines = done.stdout.decode("ascii").splitlines()
    if done.returncode != 0 or len(lines) != len(cases):
        raise SystemExit(f"driver: exit {done.returncode}, {len(lines)} answers "
                         f"for {len(cases)} records")
    return lines


def expected_line(refusal, root):
    bits = ("0" if refusal else "1") * (3 if root == 1 else 2)
    return f"{bits} {refusal.format_err_debug().encode('utf-8').hex()}" if refusal else bits + " -"


def readable(line):
    bits, _, text = line.partition(" ")
    return bits if text == "-" else f"{bits} {bytes.fromhex(text).decode('utf-8', 'replace')}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutations", type=int, default=20000)
    options = parser.parse_args()

    corpus, ref, old = load("corpus"), load("norito_ref"), load("norito_ref_db4e1e46")
    cases = corpus.cases(options.mutations)
    refusals = [ref.check(text, root) for _, root, text in cases]
    accepted = [r is None for r in refusals]
    lines = run_library(cases)
    failed = False

    wanted = [expected_line(r, case[1]) for r, case in zip(refusals, cases)]
    wrong = [i for i, line in enumerate(lines) if line != wanted[i]]
    decision = [i for i in wrong if lines[i].split()[0] != wanted[i].split()[0]]
    groups = collections.Counter(case[0] for case in cases)
    print(f"1 library against reference: {len(cases)} texts, {sum(accepted)} accepted, "
          f"{len(decision)} different decisions, {len(wrong) - len(decision)} different texts")
    print("  " + ", ".join(f"{g} {k}" for g, k in groups.items()))
    for i in wrong[:20]:
        print(f"  differs: {cases[i][:2]} {cases[i][2][:80]!r}\n"
              f"    library   {readable(lines[i])[:300]}\n    reference {readable(wanted[i])[:300]}")
    failed |= bool(wrong)

    drift = [i for i, (_, root, text) in enumerate(cases)
             if old.decide(text, root)[0] != accepted[i]]
    print(f"2 reference 8ad73c5c against db4e1e46: {len(drift)} differences")
    failed |= bool(drift)

    classes = collections.Counter(corpus.error_class(r) for r in refusals if r is not None)
    missing = sorted(set(corpus.EXPECTED) - set(classes))
    print(f"3 error classes reached: {len(classes)}, missing {missing}")
    for name, count in classes.most_common():
        print(f"  {count:6} {name}")
    failed |= bool(missing)

    written = [i for i, case in enumerate(cases) if case[0] not in ("mutated", "many keys")]
    print(f"4 wrong references: {len(corpus.WRONG)}, each on the {len(written)} texts "
          f"outside the two random groups")
    for title, old_text, new_text in corpus.WRONG:
        bad = load("norito_ref", (old_text, new_text))
        found = crashed = 0
        for i in written:
            _, root, text = cases[i]
            try:
                answer = bad.check(text, root)
            except Exception:           # the wrong reference ran into a text it cannot read
                crashed += 1
                continue
            found += lines[i] != expected_line(answer, root)
        note = f" ({crashed} crashed)" if crashed else ""
        print(f"  {found:6} reported  {title}{note}" + ("" if found else "   NOT REPORTED"))
        failed |= not found
    print("FAILED" if failed else "ok")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
