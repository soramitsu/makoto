#!/usr/bin/env python3
"""Check the seeded retail inputs in the Lean kernel.

Regenerate every imported proof from the two matching chain builds and
the checked Core. This is a supplemental input qualification, independent
of live Sail execution. The optional register graph checks transfer the
same source result to alternate entries. Binding a machine image to these
rows and establishing the execution observations remain separate obligations.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

if __package__:
    from . import vector_continuous as continuous
else:
    import vector_continuous as continuous

split = continuous.split
check, read, digest = split.check, split.read, split.digest
HERE = Path(__file__).resolve().parent
DRIVER = {
    "main.rs": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45",
    "selfcheck.rs": "f603fdbc75e29f8aee87b1c8f0a1b75d2d1ae51803971ccd1769c54d4ef1b2cd",
}
SEED = 0x0123456789abcdef
MASK = 2**64-1
ROWS = 1_000_000
WIDTH = 65535
CHUNK = 512
BLOCKS = 16


def candidates(columns):
    """Untrusted checkpoints. The kernel recomputes all draws and sums."""
    cursor = SEED
    kind, *amounts, flag = columns
    due_bytes, paid_bytes, waived, counts, qualifiers, charged = (
        memoryview(data).cast("Q") for data in amounts
    )

    def draw():
        nonlocal cursor
        cursor ^= cursor >> 12
        cursor ^= (cursor << 25) & MASK
        cursor ^= cursor >> 27
        return cursor*0x2545f4914f6cdd1d & MASK

    m = s = c = w = p = q = f = 0
    yield cursor, m, s, c, w, p, q, f
    for j in range(ROWS):
        if draw() % 5 == 0:
            due = (100, 200, 300, 500, 1000)[draw() % 5]
            paid = draw() % due if draw() % 10 == 0 else due
            m += 1
            s += due
            c += paid
            w += due-paid
            expected = (0, due, paid, due-paid, 0, 0, 0, 4)
        else:
            count = 1+draw() % 3
            paid = 0 if draw() % 3 == 0 else 10*count
            p += 1
            q += count
            f += paid
            expected = (1, paid, paid, 0, count, count, paid, 11)
        check((kind[j], due_bytes[j], paid_bytes[j], waived[j], counts[j], qualifiers[j],
               charged[j], flag[j]) == expected, "different seeded column bytes")
        yield cursor, m, s, c, w, p, q, f


def literal(row):
    return "⟨" + ",".join(map(str, row)) + "⟩"


def theorem(name, steps, start, end):
    return f"theorem {name} : Span {steps} {literal(start)} {literal(end)} := by"


def slices(columns):
    """Use small equalities so kernel reduction keeps bounded working space."""
    stream = candidates(columns)
    initial = next(stream)
    for block, lo in enumerate(range(0, ROWS, WIDTH)):
        count = min(WIDTH, ROWS-lo)
        first = initial
        name = f"RetailChunk{block:02d}"
        lines = ["import RetailDraw", f"namespace NiuePay.{name}", "open RetailDraw",
                 "set_option maxRecDepth 100000", "set_option maxHeartbeats 5000000", ""]
        proofs = []
        for j, consumed in enumerate(range(0, count, CHUNK)):
            width = min(count-consumed, CHUNK)
            for _ in range(width):
                end = next(stream)
            part = f"part{j}"
            lines += ["private "+theorem(part, width, initial, end),
                      "  apply verify", "  decide +kernel", ""]
            proofs.append(part)
            initial = end
        while len(proofs) > 1:
            proofs = [f"(combine {proofs[j]} {proofs[j+1]})" if j+1 < len(proofs) else proofs[j]
                      for j in range(0, len(proofs), 2)]
        lines += [theorem("batch", count, first, initial), f"  exact {proofs[0]}",
                  "", "#print axioms batch", f"end NiuePay.{name}"]
        yield name, first, initial, ("\n".join(lines)+"\n").encode()
    check(next(stream, None) is None, "unfinished generator")


def certificate(names, ends):
    """Connect the independent batches, including the partial sixteenth call."""
    lines = ["import RetailSeed", *(f"import {name}" for name in names), "",
             "namespace NiuePay.RetailCertificate", "open RetailDraw",
             "open RetailSeed (atPrefix million extent output)",
             "open RetailResult (aggregate)", "open RetailPrefixes (sumsAt Sums)",
             "set_option autoImplicit false", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 4000000", "",
             "private theorem total (k n : Nat) (size : extent k = n) {s : State}",
             "    (checked : Span n initial s) (sum : output s = sumsAt k) :",
             "    aggregate (million.take (k*65535)) = sumsAt k := by",
             "  rw [atPrefix,size,checked.runs,sum]", ""]
    for k, state in enumerate(ends):
        n = min(k*WIDTH, ROWS)
        proof = f"combine reached{k-1} {names[k-1]}.batch" if k else "⟨rfl⟩"
        lines += [f"private theorem reached{k} : Span {n} initial {literal(state)} :=",
                  f"  {proof}", ""]
    indices = range(len(ends))
    cases = " ∨ ".join(f"k = {i}" for i in indices)
    subst = " | ".join("rfl" for _ in indices)
    lines += [f"theorem cursor : (walk {ROWS} initial).cursor = {ends[-1][0]} :=",
              f"  congrArg State.cursor reached{BLOCKS}.runs", "",
              "theorem sums : Sums million := by", "  intro k hk",
              f"  have cover : {cases} := by omega", f"  rcases cover with {subst}"]
    for k in indices:
        lines.append(f"  · exact total {k} {min(k*WIDTH, ROWS)} (by decide) reached{k} rfl")
    lines += ["", "#print axioms cursor", "#print axioms sums", "end NiuePay.RetailCertificate"]
    return ("\n".join(lines)+"\n").encode()


def prepare(evidence, support=None, *, trial=None):
    """Rebuild all inputs. Never import a Lean binary from an evidence directory."""
    for variant in ("niuepay-vector", "niuepay-vector-rebuild"):
        for file, pin in DRIVER.items():
            data = read(evidence/variant/"chain"/file, 0x20000, "bad retail driver")
            check(digest(data) == pin, "changed retail driver")
    source = split.vector_verify.source(evidence)
    if trial is None:
        trial = split.propose(evidence)
    check(trial.plan["seed"] == hex(SEED) and trial.plan["rows"] == ROWS and
          trial.plan["steps"] == continuous.STEPS and
          trial.plan["columns"] == list(map(digest, trial.columns)), "different retail workload")
    if support is None:
        sources, prints = split.proof_inputs(evidence, trial)
        for name in ("ContinuousRetail", "HiddenState", "ContinuousHidden"):
            sources[name] = (HERE/(name+".lean")).read_bytes()
            prints[name] = continuous.PRINTS[name]
    else:
        sources, prints = continuous.proof_inputs(evidence, trial, support)
    for name, targets in (
        ("RetailDraw", "advance append join checked verify combine"),
        ("RetailSeed", "exactWord bounded generated cursor scheduled length valid take "
                       "walkBounds totals atPrefix position ordered loaded controls"),
    ):
        sources[name] = (HERE/(name+".lean")).read_bytes()
        prints[name] = (name, targets)
    batches = {}
    ends = [(SEED, 0, 0, 0, 0, 0, 0, 0)]
    for name, start, end, src in slices(trial.columns):
        check(start == ends[-1], "broken cursor chain")
        ends.append(end)
        batches[name] = src
        prints[name] = (name, "batch")
    check(len(batches) == BLOCKS and [split.schedule.ledger(s[1:]) for s in ends] ==
          trial.plan["prefixes"], "seeded prefix mismatch")
    last = {"RetailCertificate": certificate(list(batches), ends),
            "SeededRetail": (HERE/"SeededRetail.lean").read_bytes()}
    prints["RetailCertificate"] = ("RetailCertificate", "cursor sums")
    prints["SeededRetail"] = ("SeededRetail", "certified actual alternate")
    if support is not None:
        last["SeededSupport"] = (HERE/"SeededSupport.lean").read_bytes()
        prints["SeededSupport"] = ("SeededSupport", "codeRange visits reached joined transfer "
                                    "publication unfiltered restricted")
    check(list(prints) == [*sources, *batches, *last], "missing proof inputs")
    report = dict(source=source, driver_sha256=DRIVER, images=trial.images,
                  schedule=trial.plan, cursors=[hex(s[0]) for s in ends],
                  max_chunk=CHUNK, reductions=sum(s.count(b"decide +kernel") for s in batches.values()),
                  scope="seeded source, ordered initial bytes and conditional continuous machine theorems")
    return sources, batches, last, prints, report


def execution_inputs(snapshot, trial, support, archive):
    """Rebuild the decoder masks, PC program, code pages and control record."""
    if __package__:
        from . import hidden_dispatch, retail_monitor, retail_pc
    else:
        import hidden_dispatch
        import retail_monitor
        import retail_pc

    extra, prints = hidden_dispatch.proof_inputs(snapshot, support)
    fetch, pc = retail_pc.proof_inputs(trial.live[2][1], archive)
    monitor, settings = retail_monitor.proof_inputs(trial, archive)
    final = "RetailExecution"
    for files, targets in ((fetch, retail_pc.PRINTS), (monitor, retail_monitor.PRINTS),
                           ({final: (HERE/(final+".lean")).read_bytes()},
                            {final: (final, "mode visits fetch actual alternate publication")})):
        check(not extra.keys() & files.keys() and list(files) == list(targets), "proof overlap")
        extra.update(files)
        prints.update(targets)
    return extra, prints, dict(trace=pc, monitor=settings)


def qualify(evidence, output, lean_bin, jobs, snapshot=None, sail_source=None, archive=None):
    check(1 <= jobs <= 5, "choose one to five workers")
    files = snapshot, sail_source, archive
    check(all(files) or not any(files), "use --snapshot, --sail-source and --archive together")
    output.mkdir()
    out = output/"lean"
    out.mkdir()
    support = trial = None
    if archive is not None:
        trial = split.propose(evidence)
        checked = continuous.verify(trial, archive)
        support = continuous.vector_hidden.audit(snapshot, sail_source,
                                                  evidence/"niuepay-vector/chain/measure", archive)
        split.write(output/"support.json", support)
    sources, batches, last, prints, report = prepare(evidence, support, trial=trial)
    if support is not None:
        support_sha = digest((output/"support.json").read_bytes())
        checked["registers"] = continuous.register_record(support, support_sha)
        split.write(output/"checked.json", checked)
        extra, targets, execution = execution_inputs(snapshot, trial, support, archive)
        check(not extra.keys() & prints.keys() and list(extra) == list(targets), "repeated module")
        last.update(extra)
        prints.update(targets)
        monitor = execution["monitor"]
        check(monitor["request"] == checked["request_sha256"] and
              monitor["controls"] == checked["controls"]["sha256"], "changed monitor inputs")
        report.update(support_sha256=support_sha, execution=execution,
                      checked_sha256=digest((output/"checked.json").read_bytes()),
                      mode="archive consistency and conditional proof, no live execution")
    prove = split.vector_verify.residual_verify.prove
    version, modules = prove(sources, out, lean_bin, prints=prints)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")

    def batch(name):
        compiler, result = prove({name: batches[name]}, out, lean_bin, prints=prints)
        check(compiler == version, "changed Lean compiler")
        return result

    # Batches import only RetailDraw. Each runs in a separate Lean process
    # and leanchecker independently replays each resulting kernel proof.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result in pool.map(batch, batches):
            modules.update(result)
    compiler, result = prove(last, out, lean_bin, prints=prints)
    modules.update(result)
    check(compiler == version and list(modules) == list(prints), "incomplete seed qualification")
    report.update(version=version, modules=modules,
                  reports=sum(len(m["theorems"]) for m in modules.values()))
    split.write(output/"report.json", report)
    print(f"Checked {len(modules)} modules, {report['reports']} theorem reports, "
          f"{report['reductions']} kernel reductions for {ROWS} rows.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 6), default=1)
    for key in ("snapshot", "sail-source", "archive"):
        parser.add_argument("--"+key, type=Path)
    qualify(**vars(parser.parse_args(argv)))


if __name__ == "__main__":
    main()
