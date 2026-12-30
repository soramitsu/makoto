"""Check the heap-threaded refinement on top of the 293-module closure.

`--out` recompiles the whole closure, compares its transcript with the
recorded report and then checks the seven new modules. `--closure` accepts the
compiled result of that step for repeated work on the new modules only. Such
a run prints its result and writes no report.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import semantics_bodies
import semantics_link as link
from operand_proofs import HERE, check, digest, read, serialized, validate

NEW = ("SemanticsFinite", "SemanticsBehaviors", "SemanticsThreaded", "SemanticsInstances", "SemanticsBodyDuty",
       "SemanticsCondition", "SemanticsDecoder")
# Checked by semantics_bodies.py. The image comes from its report folder.
BODIES = ("TrajectoryRefl", "SemanticsMachine", "SemanticsImage", "SemanticsBodies")
# Module, original text, changed text, first theorem that must fail.
MUTATIONS = (
    ("SemanticsFinite", "| none => 256", "| none => 255", "code_injective"),
    ("SemanticsFinite", "machine d (d.init (f i)) ≠ f i := by", "machine d (d.init (f i)) = f i := by",
     "readback_bounded"),
    ("SemanticsBehaviors", "| .thrown w e => Eval invoke n", "| .thrown w e => Eval invoke y", "eval_graph"),
    ("SemanticsBehaviors", "(ends : ∀ next a b, o ≠ .ok next a b) : Steps", "(ends : True) : Steps", "history"),
    ("SemanticsThreaded", "    | .inr _,true => False\n", "    | .inr _,true => Tail c.drop e.normal h k\n", "suffix"),
    ("SemanticsThreaded", "    | .fails => False\n  drop", "    | .fails => True\n  drop", "executions"),
    ("SemanticsThreaded", "    | .diverges => s.silent (decoder j).target args t\n", "    | .diverges => True\n",
     "executions"),
    ("SemanticsThreaded", "c.drop h k → Encoded w k v\n  close", "c.drop h k → Encoded w h v\n  close", "suffix"),
    ("SemanticsThreaded", "b = .to (h,d) ∧ Holds w a h t\n", "Holds w a h t\n", "executions"),
    ("SemanticsInstances", "views isa pc fn xs w a := a = m.read isa pc fn xs w", "views _ _ _ _ _ _ := True",
     "exec_single"),
    ("SemanticsInstances", "def Same (h : Mirror α) (x : α) : Prop := h.aux = x",
     "def Same (h : Mirror α) (_ : α) : Prop := h.aux = h.aux", "lowered"),
    ("SemanticsInstances", "∃ u, m.cpu.sail n args t = .ok u",
     "∃ u, m.cpu.sail n args t = .ok u ∨ True", "mirror_duties"),
    ("SemanticsBodyDuty", "[.word 1 v.toNat] (wide v)", "[.word 1 v.toNat] 0", "outcome"),
    ("SemanticsBodyDuty", "(∀ x, Outside l x → k x = h x) → Rest t h", "k = h → Rest t h", "duty"),
    ("SemanticsBodyDuty", "[Cfinv,Axflag,Xaflag,Setpan,Sevl].contains d.target).length = 8",
     "[Cfinv,Axflag,Xaflag,Setpan,Sevl].contains d.target).length = 9", "decoders"),
    ("SemanticsCondition", "old (55 + odd i))", "old (54 + odd i))", "passed_seven"),
    ("SemanticsDecoder", "      if x = 15 then .error .aborted else ended c z v n el el0 pan cond 1 (16+k)",
     "      if x = 14 then .error .aborted else ended c z v n el el0 pan cond 1 (16+k)", "call_a1"),
    ("SemanticsDecoder", "condField a.regs.word == 15 then .exception", "condField a.regs.word == 14 then .exception",
     "sail_a1"),
    ("SemanticsDecoder", "| a1 : Passes w 2137 (wide (condField w))", "| a1 : Passes w 2137 0", "follows"),
    ("SemanticsDecoder", "Represents l k (Sail.sevl r) ∧ Writes [7] l h k) out",
     "Represents l k (Sail.sevl r) ∧ Writes [] l h k) out", "follows"),
    ("SemanticsDecoder", "| .exception (.failed _) => ∃ e, out = .error e ∧ (e = .aborted ∨ Refused l limit e)",
     "| .exception (.failed _) => ∃ e, out = .error e ∧ e = .undefined", "follows"),
)
# Compiled function, original text, changed text, module and first theorem that must fail.
IMAGES = (
    ("zConditionHolds", "icmp eq i64 %56, 1", "icmp eq i64 %56, 0", "SemanticsCondition", "passed_seven"),
    (semantics_bodies.DECODERS[0], "icmp ne i64 %14, 15", "icmp ne i64 %14, 14", "SemanticsDecoder", "call_a1"),
    (semantics_bodies.DECODERS[1], "label %11, label %13", "label %13, label %11", "SemanticsDecoder", "skip_t1"),
    ("sail_assert", "label %8, label %9", "label %9, label %8", "SemanticsDecoder", "call_a1"),
)


def module(name):
    return read(HERE/(name+".lean"), 1 << 20).decode()


class Proof:
    def __init__(self, work, lean):
        self.work, self.lean = work, lean
        self.env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="2",
                        PATH=str(lean)+":/usr/bin:/bin")

    def run(self, tool, *args):
        return subprocess.run([self.lean/tool, *args], cwd=self.work, env=self.env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def build(self, name, text):
        (self.work/(name+".lean")).write_text(text)
        return self.run("lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean")

    def good(self, name):
        r = self.build(name, module(name))
        check(r.returncode == 0, name+"\n"+r.stdout[:2000])
        k = self.run("leanchecker", name)
        check(k.returncode == 0, "kernel replay "+name+"\n"+k.stdout[:2000])
        return r.stdout


def bodies(proof, folder):
    """Compile the body proofs whose sources match the given report."""
    value = json.loads(read(folder/"report.json", 1 << 20))
    for name in BODIES:
        text = read(folder/"SemanticsImage.lean", 1 << 20).decode() if name == "SemanticsImage" else module(name)
        check(digest(text.encode()) == value["modules"][name], "changed body module "+name)
        r = proof.build(name, text)
        check(r.returncode == 0, name+"\n"+r.stdout[:2000])


def failing(name, text, r, theorem):
    errors = re.findall(r"^%s[.]lean:(\d+):\d+: error" % name, r.stdout, re.M)
    check(r.returncode == 1 and errors, "accepted change for "+theorem)
    above = re.findall(r"^(?:theorem|def) (\w+)", "\n".join(text.splitlines()[:int(errors[0])]), re.M)
    check(above[-1] == theorem, "failure in %s, expected %s\n%s" % (above[-1], theorem, r.stdout[:1200]))


def reject(proof):
    for name, left, right, theorem in MUTATIONS:
        text = module(name)
        check(text.count(left) == 1, "missing control %s %d" % (theorem, text.count(left)))
        text = text.replace(left, right)
        (proof.work/"Changed.lean").write_text(text)
        r = proof.run("lean", "-j1", "Changed.lean")
        failing("Changed", text, r, theorem)
        print("Rejected altered statement in", theorem, flush=True)


def recompile(proof, semantics):
    """Change one compiled function and rebuild every proof up to the failure."""
    texts = semantics_bodies.listings(semantics)
    for function, left, right, module_, theorem in IMAGES:
        changed = semantics_bodies.lower(*semantics_bodies.change(texts, function, left, right))[0]
        for name in ("SemanticsImage", "SemanticsBodies", "SemanticsBodyDuty", "SemanticsCondition"):
            text = changed if name == "SemanticsImage" else module(name)
            r = proof.build(name, text)
            if name == module_:
                break
            check(r.returncode == 0, "early failure in "+name+"\n"+r.stdout[:1200])
        else:
            name, text = module_, module(module_)
            r = proof.build(name, text)
        failing(name, text, r, theorem)
        print("Rejected altered", function, "in", theorem, flush=True)


def report(logs, folder, recorded=None):
    drivers = {"semantics_threaded.py": digest(read(Path(__file__), 1 << 20))}
    if recorded is not None:
        drivers = json.loads(link.ir.record("threaded", drivers, {"semantics_threaded.py": recorded},
                                           args=(link.ir.PLAN,)))
    claims = validate({n: module(n) for n in NEW}, {n: logs[n] for n in NEW})
    return serialized({"parent": link.REACHED_REPORT, "modules": {n: digest(module(n).encode()) for n in NEW},
                       "logs": {n: logs[n] for n in NEW}, "claims": claims, "controls": [len(MUTATIONS), len(IMAGES)],
                       "bodies": digest(read(folder/"report.json", 1 << 20)),
                       "driver": drivers["semantics_threaded.py"]})


def closure(a, work, lean):
    inputs = a.semantics, a.packet, a.arm, a.integrated
    (parents, _, _, _), added, _, _ = link.inputs(a.semantics, a.integrated)
    old, _, _, _ = link.decode_inputs(a.packet, a.arm, a.integrated)
    modules = old | parents | added | {n: read(HERE/(n+".lean"), 1 << 20).decode()
                                      for n in ("SemanticsPending", "SemanticsABI", link.NAME)}
    # leanchecker starts lean by name.
    os.environ["PATH"] = str(lean)+os.pathsep+os.environ.get("PATH", "")
    logs = link.audit.replay(modules, work, lean, a.jobs)
    check(digest(link.compare_reached(*inputs, logs)) == link.REACHED_REPORT, "changed proof transcript")
    print("Rechecked all", len(logs), "parent modules.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("semantics", "integrated", "packet", "arm"):
        p.add_argument("--"+name, type=Path)
    p.add_argument("--bodies", type=Path, required=True)
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--jobs", type=int, choices=range(1, 11), default=3)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--closure", type=Path)
    a = p.parse_args()
    if a.archive:
        old = read(a.archive/"report.json", 1 << 20)
        value = json.loads(old)
        check(report(value["logs"], a.bodies, value["driver"]) == old, "changed report")
        print("Matched", value["claims"], "threaded proof records", digest(old))
        return
    check(a.lean_bin and a.semantics, "missing --lean-bin or --semantics")
    lean = a.lean_bin.resolve()
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()/"proof"
        if a.closure:
            shutil.copytree(a.closure, work, ignore=lambda _, names: [n for n in names if not n.endswith(".olean")])
        else:
            closure(a, work, lean)
        proof = Proof(work, lean)
        bodies(proof, a.bodies)
        logs = {n: proof.good(n) for n in NEW}
        data = report(logs, a.bodies)
        reject(proof)
        recompile(proof, a.semantics)
    if a.out:
        a.out.mkdir(parents=True)
        (a.out/"report.json").write_bytes(data)
    print("Checked", len(NEW), "new modules and rejected", len(MUTATIONS), "changed statements and",
          len(IMAGES), "changed functions.", digest(data))


if __name__ == "__main__":
    main()
