"""Prove the linked field backpatch returns for every cursor, capacity and prefix width."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from field_marks import bind
from flow import linkage
from length_write import W, width_partition_lemmas
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import lean_module
from release.fields import FieldTrace, PARTITION, execute, field_cases
from utf8 import Routine


WALK = """open Norito.Release.Bounds Norito.Native.Flow
def walk (code : Array Nat) : Nat → Nat → List (Nat × Bool) → Option Nat
  | 0, _, _ => none
  | fuel+1, pc, guards => do
    guard (entryPC ≤ pc && (pc-entryPC)%4 == 0)
    let op ← decode env false entryPC (entryPC + 4*code.size) pc (← code[(pc-entryPC)/4]?)
    match op with
    | .ret => guard guards.isEmpty; return 1
    | .go dst => return 1 + (← walk code fuel dst guards)
    | .choose a b =>
      let (position, test) :: tail := guards | none
      guard (position == pc)
      return 1 + (← walk code fuel (if test then b else a) tail)
    | _ => none
"""


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bind(core)
    entry, = [i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module":"payload","name":"finish_field"}]
    start, raw = image.core_entries(core)[entry]
    routine = Routine(start, raw)
    imports, _ = linkage(image)
    memmove, = [p for p, symbol in imports.items() if symbol == "_memmove"]
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    source = ["import ControlBounds", "namespace FieldProgress", "set_option maxRecDepth 16384",
              "set_option maxHeartbeats 4000000", "set_option linter.unusedVariables false",
              "set_option linter.unusedSimpArgs false", f"def entryPC := {start}", f"def raw : Array Nat := #{list(routine.words)}",
              f"def env : Norito.Native.Flow.Env := ⟨#[],#[{memmove}],#[],#[]⟩", WALK, PARTITION,
              width_partition_lemmas()[-1],
              f"theorem childSize (pos child lim r : Int) (_p : 0 ≤ pos) (_r : 0 ≤ r)"
              f" (_space : pos+r ≤ child ∧ child ≤ lim ∧ lim < {W}) :"
              f" 0 ≤ child-(pos+r) ∧ child-(pos+r) < {W} := by omega"]
    paths = {}
    costs = {}
    for layout, width, region in field_cases():
        trace = FieldTrace(layout, width, region)
        guards = []
        count = execute(routine, imports, trace, guards)
        label = f"layout{layout}_width{width}_{region}"
        costs[label] = count
        choices = "[" + ",".join(f"({pc},{str(taken).lower()})" for pc, _, taken in guards) + "]"
        path = (choices, count)
        if path not in paths:
            name = f"path{len(paths)}"
            source += [f"theorem {name} : walk raw {count} entryPC {choices} = some {count} := by decide +kernel"]
            paths[path] = name
        symbolic = "[" + ",".join(f"({pc},decide ({predicate}))" for pc, predicate, _ in guards) + "]"
        source += [f"theorem {label} {trace.hypotheses()} : walk raw {count} entryPC {symbolic} = some {count} := by"]
        keys = {}
        for _, predicate, taken in guards:
            if predicate not in keys:
                key = f"h{len(keys)}"
                keys[predicate] = key
                value = str(taken).lower()
                source += [f"  have {key} : decide ({predicate}) = {value} := by apply decide_eq_{value}; omega"]
        source += ["  simp only [" + ", ".join(keys.values()) + "]", f"  exact {paths[path]}"]
    source += [f"theorem frozenEntry : walk (raw.set! 0 0x14000000) {max(costs.values())} entryPC [] = none := by decide +kernel",
               "end FieldProgress", "#print axioms FieldProgress.layout1_width10_fit"]
    module = "\n".join(source) + "\n"
    lean_module(out, "FieldProgress", module)
    report = {"image_sha256":sha(image.data), "entries":{"payload::finish_field":{"pc":start,
              "instruction_bound_including_ret":max(costs.values()), "instruction_counts":costs}},
              "proof_sha256":sha(module.encode()), "classes":len(costs), "distinct_paths":len(paths),
              "domain":"valid initialized mutable slice descriptor, nonwrapping byte range, typed Layout, private stack and returning Darwin memmove"}
    write_json(out / "field-progress.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), json.loads(args.core.read_bytes()), args.out)
    print(f"Checked {report['classes']} field backpatch classes")
