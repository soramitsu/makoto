#!/usr/bin/env python3
"""Give the native checker goals that are known to be false.

The other searches change programs, so the checker sees only goals that Ukehi writes for
programs that work. This one takes the goals of real programs, changes them, and looks for
values that satisfy every hypothesis and falsify the claim. A changed goal with such values
must stay open. `goal_claims.rs` has the evaluator, which shares no code with the checker.

    python3.12 -B formal/search/goals.py --work DIR --seeds 0 40 --jobs 4

The run adds the module to a copy of the compiler and never to the source tree. The copy also
holds the planted defects, all switched off. With `--controls` the run goes on to switch them
on one at a time, and then takes the goals that reached the changed place. It succeeds only if
the checker accepts a false goal for each of them.
"""
import argparse, collections, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import arithmetic_claims, collection_claims, contract_claims, data_programs  # noqa: E402

MODULES = ("goals.py", "goal_claims.rs", "boundary_goals.mkt", "arithmetic_claims.py", "collection_claims.py", "contract_claims.py", "data_programs.py")
NATIVE, UKEHI = "crates/kamotsu/src/native_proof/", "crates/ukehi/src/"
# Planted defects, each in another rule. PLANTED is true only while that defect is active. It
# also records that a check got there.
# name: (file, original text, text with the defect)
CONTROLS = {
    "equality": (NATIVE + "lower.rs", "let le = self.nonnegative(neg);", "let le = if PLANTED { ge } else { self.nonnegative(neg) };"),
    "strict-quotient": (NATIVE + "division.rs", "            le(product.clone(), n.clone()),", "            if PLANTED { lt(product.clone(), n.clone()) } else { le(product.clone(), n.clone()) },"),
    "remainder-sign": (NATIVE + "truncation.rs", "add(imp(le(int(0), x.clone()), le(int(0), r.clone())));", "add(if PLANTED { le(int(0), r.clone()) } else { imp(le(int(0), x.clone()), le(int(0), r.clone())) });"),
    "signed-full-mask": (NATIVE + "masks.rs", "&& (!sign || m < modulus / 2) =>", "&& (PLANTED || !sign || m < modulus / 2) =>"),
    "or-of-bounds": (NATIVE + "ranges.rs", "a.hi.zip(b.hi).map(|(x, y)| x.max(y))", "a.hi.zip(b.hi).map(|(x, y)| if PLANTED { x.min(y) } else { x.max(y) })"),
    "read-after-update": (NATIVE + "ranges.rs", "old.hull(self.bounds(v, d + 1))", "{ let new = self.bounds(v, d + 1); if PLANTED { new } else { old.hull(new) } }"),
    "spread-write": (NATIVE + "reads.rs", "self.relation(Op::Eq, at.clone(), i.clone()),\n                self.in_bounds(base, at),", "self.relation(if PLANTED { Op::Le } else { Op::Eq }, at.clone(), i.clone()),\n                self.in_bounds(base, at),"),
    "dropped-offset": (NATIVE + "reads.rs", "let at = infix(Op::Add, start, i.clone());", "let at = if PLANTED { i.clone() } else { infix(Op::Add, start, i.clone()) };"),
    "strict-order": (NATIVE + "congruence/order.rs", "Op::Lt | Op::Gt => (at_most(b, a, -1), at_most(a, b, 0)),", "Op::Lt | Op::Gt => (at_most(b, a, if PLANTED { 0 } else { -1 }), at_most(a, b, 0)),"),
    "lost-payload": (NATIVE + "options.rs", "imp(tag_is_true(&a.tag), eq(a.value, b.value)),", "if PLANTED { Term::True } else { imp(tag_is_true(&a.tag), eq(a.value, b.value)) },"),
    "wrapped-word": (NATIVE + "words.rs", "self.fact(imp(within(&x, lo, hi), eq(result.clone(), x)));", "self.fact(if PLANTED { eq(result.clone(), x) } else { imp(within(&x, lo, hi), eq(result.clone(), x)) });"),
    "wide-remainder": (NATIVE + "discrete.rs", "le(int(lo), (**n).clone()),", "le(int(if PLANTED { lo - 1 } else { lo }), (**n).clone()),"),
    "zero-divisor": (NATIVE + "integers.rs", "let pos = lt(int(0), d.as_ref().clone());", "let pos = if PLANTED { le(int(0), d.as_ref().clone()) } else { lt(int(0), d.as_ref().clone()) };"),
    "merged-cells": (NATIVE + "frames/cells.rs", "if let Some(first) = groups.iter().find(|o| o.list == s && o.sum == key) {", "if let Some(first) = groups.iter().find(|o| PLANTED && o.list == s && o.index != i) {\n            graph.add(first.read.clone(), read.clone(), vec![])?;\n        }\n        if let Some(first) = groups.iter().find(|o| o.list == s && o.sum == key) {"),
    "unbounded-write": (NATIVE + "frames/observations.rs", "bounds.claim = and(le(int(0), k.clone()), lt(k.clone(), seq_len(s.clone())));", "let end = seq_len(s.clone());\n            bounds.claim = and(le(int(0), k.clone()), if PLANTED { le(k.clone(), end) } else { lt(k.clone(), end) });"),
    "write-in-slice": (NATIVE + "frames.rs", "ukehi::term::le(b.clone(), i.clone()),", "ukehi::term::le(if PLANTED { a.clone() } else { b.clone() }, i.clone()),"),
    "unequal-lengths": (NATIVE + "frames.rs", "pending.push((eq(n, seq_len(*b)), false, false));", "if !PLANTED { pending.push((eq(n, seq_len(*b)), false, false)); }"),
    "long-slice": (NATIVE + "frames/accepted.rs", "ukehi::term::le(b.clone(), ukehi::term::seq_len(base)),", "if PLANTED { Term::True } else { ukehi::term::le(b.clone(), ukehi::term::seq_len(base)) },"),
    "empty-interval": (NATIVE + "instantiate.rs", "imp(ukehi::term::le(*end.clone(), *start.clone()), term.clone())", "if PLANTED { term.clone() } else { imp(ukehi::term::le(*end.clone(), *start.clone()), term.clone()) }"),
    "sum-after-write": (NATIVE + "sums.rs", "let value = infix(Op::Add, infix(Op::Sub, old, cell), v.clone());", "let value = infix(Op::Add, if PLANTED { old } else { infix(Op::Sub, old, cell) }, v.clone());"),
    "missing-none": (NATIVE + "cases.rs", "let none = eq(b.bv.var(), Term::NoneLit((**c).clone()));", "let none = if PLANTED { Term::False } else { eq(b.bv.var(), Term::NoneLit((**c).clone())) };"),
    "missing-case": (NATIVE + "finite.rs", "(infix(Op::Ge, Term::Var(x), int(end)), None),", "(infix(if PLANTED { Op::Gt } else { Op::Ge }, Term::Var(x), int(end)), None),"),
    "missing-else": (NATIVE + "conditionals.rs", "and(not(condition), eq(value.var(), no)),", "if PLANTED { Term::False } else { and(not(condition), eq(value.var(), no)) },"),
    "packed-range": (NATIVE + "packed.rs", "le(word.clone(), int(modulus - 1))),", "le(word.clone(), int(if PLANTED { modulus - 2 } else { modulus - 1 }))),"),
    "prefix-length": (NATIVE + "prefix_fold.rs", "imp(in_range, eq(seq_len(now.clone()), end.clone())),", "if PLANTED { eq(seq_len(now.clone()), end.clone()) } else { imp(in_range, eq(seq_len(now.clone()), end.clone())) },"),
    "function-maximum": (NATIVE + "function_bounds.rs", "and(le(int(l), call.clone()), le(call.clone(), int(h)))", "and(le(int(l), call.clone()), le(call.clone(), int(if PLANTED { h - 1 } else { h })))"),
    "interval-order": (UKEHI + "ground/interval.rs", "Op::Lt => (h < u, l >= v),", "Op::Lt => (if PLANTED { h <= u } else { h < u }, l >= v),"),
    "context-order": (UKEHI + "ground/context.rs", "Op::Lt => (lt(h, u), le(v, l)),", "Op::Lt => (if PLANTED { le(h, u) } else { lt(h, u) }, le(v, l)),"),
    "repeated-identity": (NATIVE + "mod.rs", "if goal.repeats_identity() {", "if !PLANTED && goal.repeats_identity() {"),
    "short-slice": (UKEHI + "ground.rs", "V::List(c.clone(), Arc::from(&xs[lo..hi]))", "V::List(c.clone(), Arc::from(&xs[lo..if PLANTED && hi > lo { hi - 1 } else { hi }]))"),
    "induction-domain": (UKEHI + "equations/induction.rs", "if guard.is_true() { p } else { imp(guard, p) },", "if PLANTED || guard.is_true() { p } else { imp(guard, p) },"),
}


def sources(folder, first, end):
    """Write the programs whose goals are used, and return how many there are of each kind."""
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    counts = collections.Counter()

    def write(kind, name, text):
        counts[kind] += 1
        (folder / f"{kind}-{name}.mkt").write_text(text)

    for seed in range(first, end):
        write("data", f"{seed:05}", data_programs.Gen(seed).program())
        write("arithmetic", f"{seed:05}", arithmetic_claims.program(seed, count=4))
        write("contracts", f"{seed:05}", contract_claims.program(seed, count=4))
        write("collections", f"{seed:05}", collection_claims.program(seed, count=3))
    for file in sorted((HERE / "targets").glob("*.mkt")):
        write("target", file.stem, file.read_text())
    write("target", "boundaries", (HERE / "boundary_goals.mkt").read_text())
    # The programs of the rule tests reach rules that the generated ones do not.
    for kind, tree in (("rules", "crates/kamotsu/src/native_proof"), ("rules", "crates/ukehi/src"), ("tests", "crates/kamotsu/tests")):
        for file in sorted((ROOT / tree).rglob("*.rs")):
            for n, text in enumerate(re.findall(r'r#"(.*?)"#', file.read_text(), re.S)):
                if re.search(r"^\s*(pub )?fn \w", text, re.M) and "{{" not in text:
                    write(kind, f"{file.relative_to(ROOT / tree).with_suffix('').as_posix().replace('/', '-')}-{n:02}", text)
    return counts


def build(work):
    """A copy of the compiler with the harness and all defects. Without GOAL_DEFECT none is active."""
    source, target = work / "source", work / "target"
    for name in ("Cargo.toml", "Cargo.lock", "crates", "std", "examples", "formal", "kotowari", "docs"):
        item, new = ROOT / name, source / name
        if item.is_dir():
            subprocess.run(["rsync", "-a", "--delete", "--checksum", "--exclude=.lake", "--exclude=target", "--exclude=__pycache__", f"{item}/", f"{new}/"], check=True)
        else:
            source.mkdir(parents=True, exist_ok=True)
            shutil.copy2(item, new)

    def change(file, edit):
        path = source / file
        path.write_text(edit(path.read_text()))

    for number, (name, (file, old, new)) in enumerate(CONTROLS.items(), 1):
        def plant(text):
            if text.count(old) != 1:
                sys.exit(f"{name}: expected one occurrence of the original text in {file}, found {text.count(old)}")
            return text.replace(old, new.replace("PLANTED", f'{"crate" if file.startswith(UKEHI) else "ukehi"}::planted({number})'))
        change(file, plant)
    change(UKEHI + "lib.rs", lambda text: text + '''
static REACHED: [std::sync::atomic::AtomicBool; 64] = [const { std::sync::atomic::AtomicBool::new(false) }; 64];
pub fn planted(number: usize) -> bool {
    static ACTIVE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    REACHED[number].store(true, std::sync::atomic::Ordering::Relaxed);
    *ACTIVE.get_or_init(|| std::env::var("GOAL_DEFECT").ok().and_then(|n| n.parse().ok()).unwrap_or(0)) == number
}
/// Whether a check has reached this place since the last call.
pub fn reached(number: usize) -> bool {
    REACHED[number].swap(false, std::sync::atomic::Ordering::Relaxed)
}
''')
    shutil.copy2(HERE / "goal_claims.rs", source / NATIVE / "goal_claims.rs")
    change(NATIVE + "mod.rs", lambda text: text + "\npub mod goal_claims;\n")

    def visible(text):
        for name in ("fn normalize(mut g: Goal)", "fn expand(step: Step, g: &Goal, defs: &DefinitionBodies)"):
            if text.count("\n" + name) != 1:
                sys.exit(f"proof trees: expected one {name}")
            text = text.replace("\n" + name, "\npub(super) " + name)
        return text
    change(NATIVE + "derivation.rs", visible)
    (source / "crates/kamotsu/examples/goal_claims.rs").write_text(
        "fn main() {\n    std::thread::Builder::new().stack_size(256 << 20).spawn(kamotsu::native_proof::goal_claims::run).unwrap().join().unwrap();\n}\n")
    r = subprocess.run(["cargo", "build", "--release", "--locked", "--offline", "--message-format", "json", "-j", os.environ.get("CARGO_BUILD_JOBS", "4"), "-p", "kamotsu", "--example", "goal_claims"],
                       cwd=source, env={**os.environ, "CARGO_TARGET_DIR": str(target)}, stdout=subprocess.PIPE, text=True)
    made = [x["executable"] for x in map(json.loads, r.stdout.splitlines()) if x.get("executable") and x["target"]["name"] == "goal_claims"]
    if r.returncode or len(made) != 1:
        for x in map(json.loads, r.stdout.splitlines()):
            if x.get("reason") == "compiler-message" and x["message"]["level"] == "error":
                print(x["message"]["rendered"], file=sys.stderr)
        sys.exit("the harness did not build")
    kept = work / "harness"
    shutil.copy2(made[0], kept)
    return kept


def execute(harness, folder, a, defect="", only=None):
    """The lines of all parts, and the exit codes. With a defect all parts end at the first finding."""
    name = defect or "plain"
    parts, stop, runs = [a.work / f"part-{name}-{k}.jsonl" for k in range(a.jobs)], a.work / f"stop-{name}", []
    stop.unlink(missing_ok=True)
    for k, part in enumerate(parts):
        part.unlink(missing_ok=True)
        env = {**os.environ, "GOAL_SOURCES": str(folder), "GOAL_REPORT": str(part), "GOAL_SHARE": str(k), "GOAL_SHARES": str(a.jobs),
               "GOAL_CHANGES": str(a.more if defect else a.changes), "GOAL_TRIES": str(a.tries), "GOAL_MOST": str(a.most), "GOAL_DEFECT": str(list(CONTROLS).index(defect) + 1 if defect else 0), "GOAL_PLACES": str(len(CONTROLS)), "GOAL_HIDES": str(int(a.hides)), "GOAL_ATTACK": str(a.attack)}
        if defect:
            env |= {"GOAL_STOP": str(stop), "GOAL_ONLY": str(only)}
        runs.append(subprocess.Popen([str(harness)], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
    codes = [r.wait() for r in runs]
    return sorted((json.loads(x) for part in parts for x in part.read_text().splitlines()), key=lambda x: x["file"]), codes


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--seeds", type=int, nargs=2, metavar=("FIRST", "END"), default=(0, 40))
    p.add_argument("--changes", type=int, default=20, help="changed versions of each goal")
    p.add_argument("--more", type=int, default=60, help="changed versions of each goal of a control")
    p.add_argument("--tries", type=int, default=40, help="attempts to find values for each version")
    p.add_argument("--most", type=int, default=100, help="goals taken from each program or package, spread over all of them")
    p.add_argument("--core", type=Path, nargs="*", default=[], help="Core programs from `makotoc emit-core`, named NAME.v1.json or NAME.v2.json")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--controls", nargs="*", choices=CONTROLS, metavar="NAME", help="run the planted defects, all of them if none is named")
    p.add_argument("--hides", action="store_true", help="also give bound variables the identity of variables of the goal")
    p.add_argument("--attack", type=int, default=0, metavar="N", help="also write certificates for every profile, translation and proof step, and try up to N translations on each false version")
    p.add_argument("--built", action="store_true", help="use the harness that an earlier run left in the folder")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    a.work = a.work.resolve()
    a.work.mkdir(parents=True, exist_ok=True)
    hashes = {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in (*MODULES, *sorted(f"targets/{x.name}" for x in (HERE / "targets").glob("*.mkt")))}
    folder = a.work / "programs"
    programs = sources(folder, *a.seeds)
    for core in a.core:
        if not core.name.endswith((".v1.json", ".v2.json")):
            p.error(f"{core}: the name must end in .v1.json or .v2.json")
        shutil.copy2(core, folder / core.name)
        programs["packages"] += 1
    harness = a.work / "harness" if a.built else build(a.work)
    report = {"schema": "makoto.goals.v0", "seeds": a.seeds, "changes": a.changes, "tries": a.tries, "most": a.most, "hides": a.hides, "attack": a.attack, "sources": hashes,
              "core": {c.name: hashlib.sha256(c.read_bytes()).hexdigest() for c in a.core},
              "harness": hashlib.sha256(harness.read_bytes()).hexdigest(), "programs": dict(sorted(programs.items()))}
    lines, codes = execute(harness, folder, a)
    total, accepted, false, places = collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter()
    where, attack = {name: {} for name in CONTROLS}, collections.Counter()
    total["programs with goals"] = len({x["file"] for x in lines if x["goals"]})
    for x in lines:
        total.update({k: x[k] for k in ("goals", "changed", "satisfied", "false")} | {"translations tried": x["attempts"], "certificates submitted": x.get("submitted", 0)})
        accepted.update(x["accepted"])
        total["true goals that the attack proves"] += x.get("proved_by_attack", 0)
        total["false goals of the programs themselves"] += x.get("open_and_false", 0)
        attack.update(x["attack"])
        false.update(x["false_by_rule"])
        for k, name in enumerate(CONTROLS, 1):
            places[name] += x["reached"].get(str(k), 0)
            if str(k) in x["where"]:
                where[name].setdefault(x["file"], []).extend(x["where"][str(k)])
    found = [{"file": x["file"], **y} for x in lines for y in x["found"]]
    report |= {"counts": dict(sorted(total.items())), "accepted_by": dict(sorted(accepted.items())), "false_by": dict(sorted(false.items())), "attack_accepted": dict(sorted(attack.items())), "reached": dict(places), "findings": found}
    print(f"{total['goals']} goals of {total['programs with goals']} programs, {total['goals'] - accepted['open']} accepted; {total['changed']} versions tried, "
          f"{total['satisfied']} with satisfied hypotheses, {total['false']} false; {total['translations tried']} translations and {total['certificates submitted']} certificates tried; {len(found)} findings", flush=True)
    for x in found[:10]:
        print(f"  {x['file']} {x['goal']} change {x['change']}: {x['why']}")
    failed = bool(found)
    # Every part writes one line for each package.
    expected = sum(programs.values()) + (a.jobs - 1) * len(a.core)
    if any(codes) or len(lines) != expected:
        sys.exit(f"INCOMPLETE: {len(lines)} of {expected} lines; exits {codes}")
    if a.controls is not None:
        report["more"], report["controls"] = a.more, {}
        for number, name in enumerate(CONTROLS, 1):
            if a.controls and name not in a.controls:
                continue
            only = a.work / f"only-{name}.json"
            only.write_text(json.dumps(where[name]))
            lines, codes = execute(harness, folder, a, name, only)
            goals = sum(map(len, where[name].values()))
            hits = [{"file": x["file"], **y} for x in lines for y in x["found"] if y["why"] != "panic"]
            there = sum(x["reached"].get(str(number), 0) for x in lines)
            report["controls"][name] = {"found": bool(hits), "goals": goals, "false_goals_there": there, "first": hits[:1]}
            print(f"{name}: " + (f"found, {there} false goals there: {hits[0]['file']} {hits[0]['goal']}, {hits[0]['why']}" if hits else f"NOT found, {there} false goals there from {goals} goals"), flush=True)
            if any(codes):
                sys.exit(f"{name}: exits {codes}")
        failed |= not all(x["found"] for x in report["controls"].values())
    if a.report:
        a.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
