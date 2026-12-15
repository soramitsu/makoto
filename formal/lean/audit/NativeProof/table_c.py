"""Qualify the pinned C path from store construction to bucket updates."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

import append_c
import dispatch_c
import dispatch_observe
import drop_c
import drop_observe
import erase_move
import fresh_c
import grow_c
import payload_c
import replace_c
import search_c
import search_observe
from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS


# Exercise the readers without relying on their outer digest check. Include
# declarations and nested braces as well as assignments and returns.
def omissions(raw):
    require(sha256(raw).hexdigest() == PROCESS, "review the changed C table translation")
    source = raw.decode("ascii")
    readers = [
        (("mk_fn11", "mk_fn21"), lambda s: fresh_c.project(fresh_c.bodies(s.encode("ascii")))),
        (("mk_fn22",), lambda s: dispatch_c.project(s, dispatch_c.INSERT)),
        (("mk_fn24",), lambda s: dispatch_c.project(s, dispatch_c.REMOVE)),
        (("mk_i_mask", "mk_i_narrow", "mk_i_udivrem", "mk_fn25", "mk_fn26", "mk_fn27", "mk_fn33", "mk_fn38"),
         lambda s: search_c.project(s)[0]),
        (("mk_fn28", "mk_fn29"), lambda s: append_c.project(append_c.bodies(s.encode("ascii")))),
        (("mk_heap_alloc", "mk_heap_realloc", "mk_vec_grow"), grow_c.project),
        (("mk_fn30", "mk_fn31"), replace_c.project),
        (drop_c.BODIES, drop_c.project),
        ((payload_c.KEY, payload_c.VECTOR), payload_c.project),
        (("mk_fn32",), lambda s: erase_move.project(erase_move.body(s.encode("ascii")))),
    ]
    lines = source.split("\n")
    totals, altered = {}, []
    for names, read in readers:
        program = read(source)
        for name in names:
            pattern = re.compile(rf"static [^()]*\b{name}\(.*\) \{{")
            start, = (i for i, line in enumerate(lines) if pattern.fullmatch(line))
            end = lines.index("}", start)
            require(end > start + 1 and name not in totals, f"empty or repeated function {name}")
            totals[name] = end - start - 1
            for i in range(start + 1, end):
                try:
                    changed = read("\n".join(lines[:i] + lines[i + 1:]))
                except ValueError:
                    continue
                require(changed != program, f"missed omission in {name} on line {i + 1}")
                altered.append([name, i + 1, lines[i].strip()])
    require(len(totals) == 27 and sum(totals.values()) == 320, "changed C line coverage")
    # The three programs that still decode are also replayed in Lean and C.
    require(altered == [
        ["mk_fn22", 1059, "mk_drop_mk_s5(&(v1));"],
        ["mk_fn24", 1152, "v10.f1 = v12;"],
        ["mk_fn24", 1157, "mk_drop_mk_s6(&(v10));"],
    ], "unexpected accepted C omissions")
    return dict(functions=totals, cases=sum(totals.values()), changed=altered)


HERE = Path(__file__).resolve().parent
PROJECTIONS = {
    "FreshC": fresh_c, "DispatchC": dispatch_c, "SearchC": search_c,
    "GrowC": grow_c, "AppendC": append_c, "DropC": drop_c,
}
MODULES = (
    "TableC", "StoreC", "GrowHeap", "BucketHeap", "BucketLayout", "ReplaceBytes", "EraseBytes",
    "TableArena", "TableHeap", "TableHistory", "TableExit", "TableDrop", "TableBytes", "TableABI",
)


def controls(process, sanitize):
    report = omissions(process.read_bytes())
    print(f"Checked {report['cases']} line omissions across {len(report['functions'])} C bodies. "
          "Rejected 317 and detected all three changed projections.", flush=True)
    search_observe.check(process, sanitize)
    dispatch_observe.check(process, sanitize)
    drop_observe.check(process, sanitize)
    return report


def check(work, env, sanitize):
    report = controls(work / "process.c", sanitize)
    (work / "table_omissions.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for module in PROJECTIONS.values():
        module.check(work, env)
    for name in MODULES:
        prove_module(work, name, "", (HERE / f"{name}.lean.inc").read_text(encoding="utf-8"), env)
        print(f"{name} passed Lean and leanchecker.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Path, required=True, metavar="FILE")
    parser.add_argument("--sanitize", action="store_true", help="compile observers with ASan and UBSan")
    args = parser.parse_args()
    controls(args.c, args.sanitize)
