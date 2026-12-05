"""Recheck callee loan, ABI and source requirements at linked calls in closed Norito tests."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_closed import CASES, FORMAL, closed_theorem, execute
from core_expr import Terms, boolean
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from package_closed import NAMES, PackageCalls
from package_closed_mutations import check as reject_bad_loans


class FixtureDomains(PackageCalls):
    helper_total = True

    def __init__(self, core, image, terms, available, address, raw):
        super().__init__(core, image, terms, available)
        self.start = address
        self.code = words(raw)
        self.calls = defaultdict(list)

    def step(self, word, regs, get, put):
        self.instruction = word
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        word = self.instruction
        require(word >> 26 == 37, "fixture handoff is not a BL instruction")
        pc = dest - 4 * signed(word % 2**26, 26)
        index = (pc - self.start) // 4
        require(pc % 4 == 0 and 0 <= index < len(self.code) and self.code[index] == word,
                "fixture call does not resolve to this callee")
        condition = super().invoke(dest, regs, get)
        self.calls[(pc, dest)].append(condition)
        return condition


def run(image, core, out):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    routines = {a: ("::".join(core["fns"][i]["name"][k] for k in ("module","name")), raw, i)
                for i, (a, raw) in image.core_entries(core).items()}
    names = {name for name, _, _ in routines.values()}
    selected = CASES | NAMES
    sites = []
    fixtures = []
    unvisited = []
    declarations = ["import Lean", "import Std.Tactic", "set_option linter.unusedVariables false",
                    "set_option maxRecDepth 65536", "set_option maxHeartbeats 2000000"]
    for start, (name, raw, fid) in routines.items():
        if name not in selected:
            continue
        fn = core["fns"][fid]
        require(fn["ret"] == "Unit" and not any(fn[k] for k in ("effects","params","requires")),
                "requires a closed Unit fixture")
        terms = Terms()
        terms.concrete_stack = True
        calls = FixtureDomains(core, image, terms, names, start, raw)
        paths, excluded = execute(raw, {}, terms, boolean(True), 1, True, start, image, calls=calls)
        require(paths and not excluded, "incomplete fixture path model for " + name)
        # The original whole-fixture goal quantifies over arbitrary callee
        # clobbers. The per-site goals additionally discharge every implied
        # argument condition without assuming which path reached the BL.
        total, _ = terms.outcomes(paths, 1)
        declarations.append(closed_theorem(terms, f"fixture{fid}", total))
        fixtures.append(name)
        for index, word in enumerate(words(raw)):
            if word >> 26 != 37:
                continue
            pc = start + 4 * index
            dest = pc + 4 * signed(word % 2**26, 26)
            if dest in image.starts and (pc, dest) not in calls.calls:
                unvisited.append({"address": pc, "target": dest, "caller": name})
        for (pc, dest), guards in sorted(calls.calls.items()):
            claim = boolean(True)
            for guard in guards:
                claim = terms.both(claim, guard)
            theorem = f"site{pc}"
            declarations.append(closed_theorem(terms, theorem, claim))
            sites.append({"address": pc, "caller": name, "target": dest, "callee": routines[dest][0]
                          if dest in routines else image.function(dest)[0], "theorem": theorem})
    require(set(fixtures) == selected and sites, "incomplete closed fixture selection")
    source = out / "FixtureDomains.lean"
    source.write_text("\n".join(declarations) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(["lean", "-DwarningAsError=true", "-R", out, "-o", source.with_suffix(".olean"), source],
                   cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", "FixtureDomains"], cwd=FORMAL, env=env, check=True)
    controls = reject_bad_loans(image, core, literals_only=True)
    require(controls == 2, "missing literal loan controls")
    result = {"mutation_controls": controls, "unvisited_internal_calls": unvisited, "image_sha256": sha(image.data), "source_sha256": sha(source.read_bytes()),
              "domain": "closed Unit entry, valid private Darwin stack, stable guard and verified callee contracts",
              "fixtures": sorted(fixtures), "sites": sites}
    write_json(out / "domains.json", result)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    result = run(Image(args.image), json.loads(args.core.read_bytes()), args.out)
    print(f"Accepted callee domains at {len(result['sites'])} reachable fixture call sites")
