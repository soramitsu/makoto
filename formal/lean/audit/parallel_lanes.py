"""Replay complete emitted mixing maps against their source declarations."""
import argparse
from contextlib import nullcontext
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import parallel_dispatch
from parallel_callback_controls import check_callback_ranges
from parallel_pipeline_controls import check_pipeline_controls
from parallel_scalar_fallback import lift_fallback
from parallel_source_controls import check_source_controls
from parallel_guards import (BENCH, FORMAL, HERE, callback_prefix, changed, compiler, extract,
                             lift as lift_guard)

sys.path.insert(0, str(HERE / "NativeProof"))
from norito_radix import compile_adapter
sys.path.insert(0, str(BENCH))
from parallel import write_map_package


def callback(code, arity, runtime_shift, *, checked_mode):
    name, _ = extract(code, arity, runtime_shift, checked_mode=checked_mode)
    prefix = callback_prefix(name, arity)
    start = code.index(prefix) + len(prefix)
    return code[start:code.index("\n}", start) + 2]


def blocks(body, arity, runtime_shift):
    header = "    (void)args;\n"
    for slot in range(int(arity == 1) + int(runtime_shift)):
        header += f"    const uint64_t a{slot} = args[{slot}];\n"
    header += "    size_t i = 0;\n    if (mk_interleave64) for (; count - i >= 8; i += 8) {\n"
    bulk, separator, tail = body.removeprefix(header).partition(
        "    }\n    for (; i < count; ++i) {\n")
    if not body.startswith(header) or not separator or not tail.endswith("    }\n}"):
        raise ValueError("unexpected callback loops, counters or capture")
    return ((8, bulk.splitlines()), (1, tail.removesuffix("    }\n}").splitlines()))


def word_literal(s):
    # In C a leading zero selects octal. The emitter uses canonical decimal.
    literal = re.fullmatch(r"UINT64_C\((0|[1-9][0-9]*)\)", s, re.ASCII)
    if literal and int(literal[1]) < 2**64:
        return int(literal[1])
    return None


def lift(lines, arity, width, runtime_shift):
    mask = "seed" if arity == 1 else "keys j"
    params = "(input : Nat → Word) " + ("(seed : Word)" if arity == 1 else "(keys : Nat → Word)")
    args = "input seed" if arity == 1 else "input keys"
    shift_param = " (shift : Fin 64)" if runtime_shift else ""
    shift_arg = " shift" if runtime_shift else ""
    integer_shift = " (shift.val : Int)" if runtime_shift else ""
    params += shift_param
    args += shift_arg
    name = f"group{width}"
    definitions = [f"def {name} {params} : List Word :="]
    names = {"a0": "seed"} if arity == 1 else {}
    writes = []

    def operand(term):
        if term in names:
            return names[term]
        constant = word_literal(term)
        if constant is None:
            raise ValueError(f"unknown word operand {term}")
        return str(constant)

    for line in map(str.strip, lines):
        store = re.fullmatch(r"dst\[i \+ (\d+)\] = \(uint64_t\)(\w+);", line)
        if store:
            if int(store[1]) != len(writes) or store[2] not in names:
                raise ValueError(f"unexpected store {line}")
            writes.append(names[store[2]])
            continue
        if writes:
            raise ValueError("expected all reads and word operations before the first store")
        load = re.fullmatch(r"uint64_t (x\d+_\d+) = src(\d+)\[i \+ (\d+)\];", line)
        step = re.fullmatch(r"uint64_t (t\d+_\d+) = \(uint64_t\)\((\S+) (\^|\*|>>) (.+)\);", line)
        if load:
            name_lhs, slot, lane = load.groups()
            if int(slot) >= arity or int(lane) >= width:
                raise ValueError(f"out-of-group read {line}")
            rhs = f"{('input', 'keys')[int(slot)]} {lane}"
        elif step:
            name_lhs, lhs, op, right = step.groups()
            if op == ">>":
                shift = word_literal(right)
                masked = re.fullmatch(r"\(a(0|1) & (0|[1-9][0-9]*)U\)", right, re.ASCII)
                if shift is not None and shift < 64:
                    count = f"({shift} : Nat)"
                elif runtime_shift and masked and int(masked[1]) == int(arity == 1) and int(masked[2]) < 64:
                    count = f"(shift.val &&& {masked[2]})"
                else:
                    raise ValueError(f"shift outside the defined C word operations: {line}")
                rhs = f"{operand(lhs)} >>> {count}"
            else:
                rhs = f"{operand(lhs)} {'^^^' if op == '^' else '*'} {operand(right)}"
        else:
            raise ValueError(f"unrecognized callback instruction: {line}")
        if name_lhs in names:
            raise ValueError(f"redefined callback temporary: {name_lhs}")
        names[name_lhs] = name_lhs
        definitions.append(f"  let {name_lhs} : Word := {rhs}")
    if len(writes) != width:
        raise ValueError("incomplete callback stores")
    definitions.append("  [" + ", ".join(writes) + "]")
    theorem = [
        f"theorem {name}_source {params} : ({name} {args}).map unsigned =",
        f"    (List.range {width}).map (fun j => MakotoPkg.m_main.sf_mix_word",
        f"      (unsigned (input j)) (unsigned ({mask})){integer_shift}) := by",
        "  simp only [declared_word" + (" _ _ shift]" if runtime_shift else "]"),
        "  rfl",
        f"run_cmd checkLaneAxioms `Callback.{name}_source",
    ]
    reads = "(fun j => mem (src 0 + (start + j)))"
    capture = " (seed : Word)" if arity == 1 else ""
    argument = "seed" if arity == 1 else "(fun j => mem (src 1 + (start + j)))"
    declared = "fun xs => declaredMix (xs 0) " + ("seed" if arity == 1 else "(xs 1)")
    argument += shift_arg
    capture += shift_param
    declared += shift_arg
    lanes = f"(groupIndices start {width} fits)"
    theorem.extend([
        f"theorem {name}_stores (count start dst : Nat) (src : Fin {arity} → Nat){capture}",
        f"    (mem : Nat → Word) (fits : start + {width} ≤ count) (safe : MultiMap.Independent dst src count) :",
        f"    commit dst {lanes} ({name} {reads} {argument}) mem =",
        f"      {lanes}.foldl (MultiMap.step dst src (fun _ => {declared})) mem := by",
        f"  apply stores_eq_sequential safe fits mem ({declared})",
        f"  have words := words_of_unsigned ({name}_source {reads} {argument})",
        "  simpa only [declaredMix, List.map_map, Function.comp_def] using words",
        f"run_cmd checkLaneAxioms `Callback.{name}_stores",
    ])
    return "\n".join(definitions), "\n".join(theorem)


def whole_map(arity, runtime_shift, grain, steps):
    capture = (" (seed : Word)" if arity == 1 else "") + (" (shift : Fin 64)" if runtime_shift else "")
    args = (" seed" if arity == 1 else "") + (" shift" if runtime_shift else "")
    shift = " shift" if runtime_shift else ""
    mask = "seed" if arity == 1 else "(xs 1)"
    guard = "scalar" if arity == 1 else "paired"
    # The callback first advances each pointer by the worker offset, then
    # subscripts that pointer with the size_t expression i + lane.
    local = "(first.toNat + (i + BitVec.ofNat 64 j).toNat)"
    global_ = "(start + j)"

    def arguments(offset):
        keys = "seed" if arity == 1 else f"(fun j => m (src 1 + {offset}))"
        return f"(fun j => m (src 0 + {offset})) {keys}{shift}"

    lane_key = "seed" if arity == 1 else "(fun _ => xs 1)"
    lane_args = f"(fun _ => xs 0) {lane_key}{shift}"
    groups = []
    for width in (8, 1):
        groups.append(f"""def values{width} (src : Fin {arity} → Nat){capture} : GroupValues :=
  fun start m => group{width} {arguments(global_)}

def wordValues{width} (src : Fin {arity} → Nat){capture} : WordGroupValues :=
  fun first i m => group{width} {arguments(local)}

theorem wordValues{width}_exact (src : Fin {arity} → Nat){capture} {{total first count i : Word}}
    (fits : first.toNat + count.toNat ≤ total.toNat) (m : WordMemory)
    (groupFits : i.toNat + {width} ≤ count.toNat) :
    wordValues{width} src{args} first i m = values{width} src{args} (first + i).toNat m := by
  let start := (first + i).toNat
  unfold wordValues{width} values{width}
  rw [words_of_unsigned (group{width}_source {arguments(local)}),
    words_of_unsigned (group{width}_source {arguments(global_)})]
  apply congrArg (List.map (BitVec.ofInt 64))
  apply List.map_congr_left
  intro j member
  have hj := callback_pointer_offset fits groupFits (List.mem_range.mp member)
  simp only [start, hj]
run_cmd checkLaneAxioms `Callback.wordValues{width}_exact
""")
    return "\n".join(groups) + f"""
def sourceWord{capture} (xs : Fin {arity} → Word) : Word := declaredMix (xs 0) {mask}{shift}

theorem callback_result (total : Word) (dst : Nat) (src : Fin {arity} → Nat){capture}
    (safe : MultiMap.Independent dst src total.toNat) (first len : Word)
    (interleave : Bool) (fits : first.toNat + len.toNat ≤ total.toNat) (mem : WordMemory) :
    runWordCallback dst (wordValues8 src{args}) (wordValues1 src{args}) first len 0 interleave fits
      (BitVec.le_def.mpr (Nat.zero_le _)) mem =
      (groupIndices first.toNat len.toNat fits).foldl
        (MultiMap.step dst src (fun _ => sourceWord{args})) mem := by
  rw [wordCallback_from_zero dst _ _ (values8 src{args}) (values1 src{args}) first len interleave fits mem
    (fun i m h => wordValues8_exact src{args} fits m h)
    (fun i m h => wordValues1_exact src{args} fits m h)]
  exact callback_eq_sequential _ _ _ _ _ _ fits mem _
    (fun start h m => group8_stores total.toNat start dst src{args} m h safe)
    (fun start h m => group1_stores total.toNat start dst src{args} m h safe)

theorem emitted_grain : DispatchAudit.Source.grain true {steps} = some {grain} := by decide

theorem map_result (apple interleave : Bool) (count d : Word) (addresses : Fin {arity} → Word)
    (dst : Nat) (src : Fin {arity} → Nat){capture} (mem : WordMemory)
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (addresses k).toNat = src k * 8)
    (passed : GuardAudit.Source.{guard} count d addresses)
    (order : (chunks : Word) → List (Fin chunks.toNat))
    (once : ∀ chunks, DispatchAudit.Source.dispatch apple count {grain} = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat)) :
    runDispatch apple count {grain} order
      (fun first len fits => runWordCallback dst (wordValues8 src{args}) (wordValues1 src{args})
        first len 0 interleave fits (BitVec.le_def.mpr (Nat.zero_le _))) mem =
      (groupIndices (count := count.toNat) 0 count.toNat (by omega)).foldl (MultiMap.step dst src (fun _ => sourceWord{args})) mem := by
  have safe := GuardAudit.{guard}_independent count d addresses destAddress srcAddress passed
  apply dispatch_eq_sequential _ _ _ _ _ (sourceWord{args}) safe once _ mem
  exact fun first len fits m => callback_result _ dst src{args} safe first len interleave fits m

def emittedWord{capture} (xs : Fin {arity} → Word) : Word :=
  (group1 {lane_args}).headD 0

theorem emittedWord_eq{capture} : emittedWord{args} = sourceWord{args} := by
  funext xs
  exact congrArg (fun ws : List Word => ws.headD 0)
    (words_of_unsigned (group1_source {lane_args}))

theorem interleaved_result (apple interleave : Bool) (count d : Word) (addresses : Fin {arity} → Word)
    (dst : Nat) (src : Fin {arity} → Nat){capture} (mem : WordMemory)
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (addresses k).toNat = src k * 8)
    (passed : GuardAudit.Source.{guard} count d addresses)
    (order : (chunks : Word) → List (Fin chunks.toNat))
    (once : ∀ chunks, DispatchAudit.Source.dispatch apple count {grain} = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat))
    (trace : List (LaneAccess count.toNat {arity}))
    (covered : (LaneAccess.stores trace).Perm (scheduledIndices apple count {grain} order))
    (ready : LaneAccess.ready (fun _ _ => false) trace)
    (regs : LaneAccess.Registers count.toNat {arity}) :
    LaneAccess.execute dst src (emittedWord{args}) mem regs trace =
      runDispatch apple count {grain} order
        (fun first len fits => runWordCallback dst (wordValues8 src{args}) (wordValues1 src{args})
          first len 0 interleave fits (BitVec.le_def.mpr (Nat.zero_le _))) mem := by
  rw [emittedWord_eq{args}]
  have safe := GuardAudit.{guard}_independent count d addresses destAddress srcAddress passed
  exact (LaneAccess.interleaved_eq_sequential apple count {grain} order (sourceWord{args})
    safe once trace covered ready mem regs).trans
    (map_result apple interleave count d addresses dst src{args} mem destAddress srcAddress passed order once).symm

run_cmd checkLaneAxioms `Callback.emittedWord_eq
run_cmd checkLaneAxioms `Callback.interleaved_result
run_cmd checkLaneAxioms `Callback.callback_result
run_cmd checkLaneAxioms `Callback.emitted_grain
run_cmd checkLaneAxioms `Callback.map_result
"""


HEADER = """import {module}
import audit.ParallelMixCallback
import audit.ParallelMixSchedule
import audit.ParallelMixInterleaving
import audit.ParallelScalarFallback
import audit.ParallelGuards
import Lean
open Makoto.NativeLoops Makoto.NativeLoops.MixLanes
open Lean in
def checkLaneAxioms (name : Name) : Elab.Command.CommandElabM Unit := do
  for dep in ← collectAxioms name do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "{name} depends on unadmitted assumption {dep}"
namespace Callback
"""


def extract_map(ordinary, optimized, arity, runtime_shift, dispatcher):
    release = callback(optimized, arity, runtime_shift, checked_mode=False)
    if callback(ordinary, arity, runtime_shift, checked_mode=True) != release:
        raise ValueError("ordinary and release emission produced different callbacks")
    wrapper = extract(ordinary, arity, runtime_shift, checked_mode=True)[1]
    if wrapper != extract(optimized, arity, runtime_shift, checked_mode=False)[1]:
        raise ValueError("ordinary and release emission produced different guards or dispatch calls")
    if any(code.count(dispatcher) != 1 for code in (ordinary, optimized)):
        raise ValueError("expected the complete audited dispatcher in both compiler outputs")
    return release, wrapper


def emit_map(folder, arity, runtime_shift, tool):
    pkg = folder / "pkg"
    write_map_package(pkg, arity == 2, prove_result=True, runtime_shift=runtime_shift)
    env = {**os.environ, "KAMOTSU_EVIDENCE_CACHE": "off", "ELAN_HOME": str(folder / "absent-elan")}
    ordinary, optimized = [subprocess.check_output([tool, "emit-c", *flags], cwd=pkg, text=True, env=env)
                           for flags in ([], ["--release"])]
    release, wrapper = extract_map(ordinary, optimized, arity, runtime_shift, parallel_dispatch.SOURCE.read_text())
    (folder / "ordinary.c").write_text(ordinary)
    (folder / "release.c").write_text(optimized)
    check_callback_ranges(folder, ordinary, arity, runtime_shift)
    if runtime_shift:
        captures = "{v2, v3}" if arity == 1 else "{v3}"
        wrong = "{v3, v2}" if arity == 1 else "{v4}"
        altered = changed(ordinary, "(const uint64_t[])" + captures, "(const uint64_t[])" + wrong)
        try:
            callback(altered, arity, runtime_shift, checked_mode=True)
        except ValueError as error:
            if "expected every live slice" not in str(error):
                raise
        else:
            raise ValueError("accepted a changed shift argument at dispatch")
    check_source_controls(folder, tool, runtime_shift, env)
    return release, wrapper


def compile_unit(folder, env, lean, checker, name, failing=None):
    result = subprocess.run([lean, "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                             "-o", name + ".olean", name + ".lean"], cwd=folder, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if failing is None:
        if result.returncode:
            raise RuntimeError(result.stdout)
        subprocess.run([checker, name.replace("/", ".")], cwd=folder, env=env, check=True)
    elif result.returncode != 1 or not any(
            line.startswith(f"{name}.lean:{failing}:") and "error:" in line
            for line in result.stdout.splitlines()):
        raise RuntimeError("expected the changed store equation to fail: " + result.stdout)
    else:
        (folder / (name + ".log")).write_text(result.stdout)


def emitted_dispatcher(code):
    start = "#include <string.h>\n#if defined(__APPLE__)\n#include <dispatch/dispatch.h>"
    final = "static inline void mk_parallel_apply("
    if code.count(start) != 1 or code.count(final) != 1:
        raise ValueError("expected one dispatch runtime in the emitted C")
    begin = code.index(start)
    end = code.index("\n}", code.index(final, begin)) + 2
    return code[begin:end]


def shared_modules(root, cases, lean, checker, env):
    local = root / "audit"
    local.mkdir()
    dispatchers = {
        emitted_dispatcher((root / f"inputs{arity}" / emission).read_text())
        for arity in cases for emission in ("ordinary.c", "release.c")
    }
    if len(dispatchers) != 1:
        raise ValueError("ordinary, release and both arities must have the same dispatcher")
    (local / "ParallelDispatchSource.lean").write_text(parallel_dispatch.extract(
        dispatchers.pop(), parallel_dispatch.EMITTER.read_text()))
    (local / "ParallelGuardSource.lean").write_text(
        "import Std\nnamespace Makoto.NativeLoops.GuardAudit.Source\n"
        + lift_guard(cases[1][1], 1, "scalar") + lift_guard(cases[2][1], 2, "paired") + "end Source\n")
    for unit in ("ParallelDispatchSource", "ParallelGuardSource", "ParallelChunkWords", "ParallelMap",
                 "ParallelDispatch", "ParallelGuards", "ParallelMixMemory", "ParallelMixCallback",
                 "ParallelMixSchedule", "ParallelMixInterleaving", "ParallelScalarFallback"):
        if not (local / f"{unit}.lean").exists():
            shutil.copy2(HERE / f"{unit}.lean", local)
        compile_unit(root, env, lean, checker, f"audit/{unit}")


def audit(folder, arity, runtime_shift, release, wrapper, observer, lean, checker, env):
    variant = "runtime" if runtime_shift else "fixed"
    (folder / "MakotoPkg").mkdir()
    declarations = folder / "MakotoPkg/Defs.lean"
    subprocess.run([observer, folder / "pkg", declarations, folder / "observed.json"], check=True)
    module = "ParallelRuntimeMixLanes" if runtime_shift else "ParallelMixLanes"
    header = HEADER.replace("{module}", module)
    shutil.copy2(HERE / f"{module}.lean", folder)
    env = {**env, "LEAN_PATH": os.pathsep.join((str(folder), env["LEAN_PATH"]))}

    def replay(name, failing=None):
        compile_unit(folder, env, lean, checker, name, failing)

    replay("MakotoPkg/Defs")
    replay(module)
    if arity == 1 and not runtime_shift:
        octal = changed(release, "t1_5 = (uint64_t)(t0_5 >> UINT64_C(30))",
                        "t1_5 = (uint64_t)(t0_5 >> UINT64_C(030))")
        width, lines = blocks(octal, arity, runtime_shift)[0]
        try:
            lift(lines, arity, width, runtime_shift)
        except ValueError as err:
            if "shift outside the defined C word operations" not in str(err):
                raise
        else:
            raise ValueError("accepted a C octal literal as a decimal shift")
    if arity == 1:
        old = "t3_5 = (uint64_t)(t2_5 * UINT64_C(13787848793156543929))"
        controls = [("Multiplier", 8, 5, changed(release, old, old.replace("3929", "3927")))]
    else:
        controls = [("Key", 8, 6, changed(release, "x1_6 = src1[i + 6]", "x1_6 = src1[i + 7]"))]
    head, tail = release.split("    for (; i < count; ++i) {")
    controls.append(("TailValue", 1, 0, head + "    for (; i < count; ++i) {" +
                     changed(tail, "dst[i + 0] = (uint64_t)t32_0", "dst[i + 0] = (uint64_t)t30_0")))
    if runtime_shift:
        slot = int(arity == 1)
        old = f"t1_5 = (uint64_t)(t0_5 >> (a{slot} & 63U))"
        controls.append(("ShiftMask", 8, 5, changed(release, old, old.replace("63U", "31U"))))
    for label, width, lane, body in [("", None, None, release), *controls]:
        groups = {w: lift(lines, arity, w, runtime_shift) for w, lines in blocks(body, arity, runtime_shift)}
        src = header + "\n".join("\n".join(proof) for proof in groups.values())
        line = None
        if width:
            start = src.index(f"theorem group{width}_source")
            line = src[:src.index("  rfl", start)].count("\n") + 1
        else:
            grain = re.search(r"mk_parallel_apply\(out, in, count, ([1-9]\d*), args,", wrapper)[1]
            scalar_lines = blocks(body, arity, runtime_shift)[1][1]
            steps = sum(line.lstrip().startswith("uint64_t t") for line in scalar_lines)
            src += "\n" + whole_map(arity, runtime_shift, grain, steps)
            src += "\n" + lift_fallback((folder / "ordinary.c").read_text(),
                                         (folder / "release.c").read_text(), arity, runtime_shift, folder)
        unit = "Mutated" + label if width else "Stores"
        (folder / f"{unit}.lean").write_text(src + "\nend Callback\n")
        replay(unit, line)
        if not width:
            replay("ControlWitnesses")
        if width:
            keys = "5" if arity == 1 else "(fun j => BitVec.ofNat 64 (5 + 7*j))"
            mask = 5 if arity == 1 else 5 + 7*lane
            count = " 32" if runtime_shift else ""
            witness = f"""
theorem differs : (group{width} (fun j => BitVec.ofNat 64 (j+3)) {keys}{count})[{lane}]? ≠
    some (mix {lane+3} {mask}{count}) := by decide +kernel
run_cmd checkLaneAxioms `Callback.differs
end Callback
"""
            (folder / f"Witness{label}.lean").write_text(header + groups[width][0] + witness)
            replay("Witness" + label)
    print(f"{variant} shift, {arity} input stream(s): both caller models replayed against the ascending "
          f"mix_word fold on flat word memory, with {len(controls)} lane counterexamples", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--makotoc", type=Path, default=os.environ.get("MAKOTO_AUDIT_MAKOTOC"))
    cli.add_argument("--observer", type=Path, default=os.environ.get("MAKOTO_AUDIT_OBSERVER"),
                     help="pointwise_publication.rs observer built from the matching compiler source")
    cli.add_argument("--work-dir", type=Path, default=os.environ.get("MAKOTO_AUDIT_WORK_DIR"),
                     help="retain the emitted C, Lean sources and replayed modules in a new directory")
    opts = cli.parse_args()
    tool = compiler(opts.makotoc)
    lean, checker = [subprocess.check_output(["lake", "env", "which", name], cwd=FORMAL, text=True).strip()
                     for name in ("lean", "leanchecker")]
    if opts.work_dir:
        opts.work_dir = opts.work_dir.resolve()
        opts.work_dir.mkdir(parents=True)
    scratch = (nullcontext(opts.work_dir) if opts.work_dir else
               tempfile.TemporaryDirectory(prefix="makoto-parallel-lanes-"))
    with scratch as tmp:
        root = Path(tmp)
        observer = (opts.observer.resolve(strict=True) if opts.observer else
                    compile_adapter(root, HERE / "NativeProof/pointwise_publication.rs", "pointwise-publication"))
        for runtime_shift in (True, False):
            mode = root / ("runtime" if runtime_shift else "fixed")
            cases = {arity: emit_map(mode / f"inputs{arity}", arity, runtime_shift, tool) for arity in (1, 2)}
            env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(mode), str(FORMAL / ".lake/build/lib/lean")))}
            shared_modules(mode, cases, lean, checker, env)
            check_pipeline_controls(mode, runtime_shift, lean, checker, env, extract_map, blocks, emitted_dispatcher)
            for arity, (body, wrapper) in cases.items():
                audit(mode / f"inputs{arity}", arity, runtime_shift, body, wrapper, observer, lean, checker, env)


if __name__ == "__main__":
    main()
