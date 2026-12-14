"""Check the guards of the compiler's emitted one- and two-input mixing loops."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from parallel_dispatch import EMITTER, FORMAL, HERE, changed, output


ROOT = HERE.parents[2]
BENCH = ROOT / "examples/norito/benchmark"
SIZE = "    if (count > SIZE_MAX / sizeof(uint64_t)) return 0;"
DISTANCE = r"    if \(d != s(\d) && \(d > s\1 \? d - s\1 : s\1 - d\) < count( \* sizeof\(uint64_t\))?\) return 0;"
LOCAL_ATTRIBUTE = """#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif
"""


def grouped_locals(code, start, types):
    """Reconstruct the exact declarations of a caller with grouped locals."""
    # Both spellings must be inert, and a subsequent redefinition must fail.
    if code.count(LOCAL_ATTRIBUTE) != 1:
        raise ValueError("unknown local declaration attribute")
    groups = {}
    for index, ty in enumerate(types, start):
        groups.setdefault(ty, []).append(f"v{index}")
    lines = []
    for ty, names in sorted(groups.items()):
        for i in range(0, len(names), 16):
            lines.append(f"    MK_UNUSED_LOCAL {ty} {', '.join(names[i:i + 16])};")
    if code.count("MK_UNUSED_LOCAL") != len(lines) + 2:
        raise ValueError("unexpected local declaration attribute use")
    return lines


def compiler(executable):
    if executable:
        return executable.resolve(strict=True)
    build = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "makotoc", "--message-format=json"],
        cwd=ROOT, text=True,
    )
    return next(Path(record["executable"]) for record in map(json.loads, build.splitlines())
                if record.get("executable") and record["target"]["name"] == "makotoc")


def emit(tool, root, arity):
    src = root / "src"
    src.mkdir(parents=True)
    (root / "Kamotsu.toml").write_text(
        '[package]\nname = "parallel_guard_probe"\nversion = "0.1.0"\nedition = "2027"\n'
        '\n[toolchain]\nmakoto = "0.1.0"\nproof_profile = "makoto-linear/3"\n'
    )
    source = (BENCH / "map.mkt").read_text()
    if arity == 2:
        source = (changed(source, "seed: u64", "keys: &[u64]")
                  .replace("out.len() == input.len()", "out.len() == input.len() && out.len() == keys.len()"))
        source = changed(source, "input[i] ^ seed", "input[i] ^ keys[i]")
    mask = "seed" if arity == 1 else "keys[k]"
    claim = f"out[k] == mix_word(input[k], {mask})"
    source = changed(source, "\n{\n", f"\n    ensures forall |k in 0..out.len()| {claim}\n{{\n")
    source = changed(source, "        decreases out.len() - i",
                     f"        invariant forall |k in 0..i| {claim}\n        decreases out.len() - i")
    (src / "main.mkt").write_text((BENCH / "map.spec.mkt").read_text() + "\n" + source)
    return subprocess.check_output([tool, "emit-c", "--release"], cwd=root, text=True,
                                   env=dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off",
                                            ELAN_HOME=str(root / "no-elan")))


def callback_prefix(name, arity):
    input_type = "const uint64_t *" if arity == 1 else "const uint64_t *const *"
    callback = (f"static void {name}_chunk(void *out, const void *in, size_t first, size_t count,"
                " const uint64_t *args) {\n    uint64_t *dst = (uint64_t *)out + first;\n")
    for n in range(arity):
        slot = f"({input_type})in" if arity == 1 else f"(({input_type})in)[{n}]"
        callback += f"    const uint64_t *src{n} = {slot} + first;\n"
    return callback


def extract(code, arity, runtime_shift=False, *, checked_mode=True):
    input_type = "const uint64_t *" if arity == 1 else "const uint64_t *const *"
    wrapper = re.search(
        rf"^static inline int (mk_bulk_map64_\d+)\(uint64_t \*out, {re.escape(input_type)}in, "
        r"size_t count, const uint64_t \*args\) \{\n(.*?)^\}", code, re.M | re.S,
    )
    if not wrapper:
        raise ValueError("missing emitted map wrapper")
    name, body = wrapper.groups()
    dispatch, success = body.splitlines()[-2:]
    if (success != "    return 1;" or re.fullmatch(
            rf"    mk_parallel_apply\(out, in, count, [1-9]\d*, args, {name}_chunk\);", dispatch) is None):
        raise ValueError("map wrapper did not forward its checked data to the dispatcher")

    index = "v4" if runtime_shift else "v3"
    checked = f"{index} < (*v0).len"
    pointers = []
    for n in range(arity):
        checked += f" && (*v0).len <= (*v{n + 1}).len"
        pointers.append(f"((*v{n + 1}).data + {index})")
    source = pointers[0] if arity == 1 else "(const uint64_t *[]){" + ", ".join(pointers) + "}"
    captures = ["v2"] if arity == 1 else []
    if runtime_shift:
        if checked_mode:
            checked += " && v3 < 64U"
        captures.append("v3")
    arguments = "(const uint64_t[]){" + ", ".join(captures) + "}" if captures else "NULL"
    call = (f"    if ({checked} && {name}(((*v0).data + {index}), {source}, (*v0).len - {index}, "
            f"{arguments})) {index} = (*v0).len;")
    if code.count(callback_prefix(name, arity)) != 1 or code.count(call) != 1:
        raise ValueError("expected every live slice to share the checked count, base and callback slot")
    if runtime_shift:
        slice_type = "mk_slice_uint64_t"
        key = "uint64_t v2" if arity == 1 else f"{slice_type} *v2"
        params = f"{slice_type} *v0, {slice_type} *v1, {key}, uint32_t v3"
        signature = re.findall(rf"^static mk_unit mk_fn[0-9]+\({re.escape(params)}\) \{{$", code, re.M)
        if len(signature) != 1:
            raise ValueError("unknown runtime-shift parameters")
        setup = code.split(signature[0] + "\n", 1)[1].split(call, 1)[0]
        prologue = [line for n in range(arity + 1)
                    for line in (f"    {slice_type} view{n} = *v{n};", f"    v{n} = &view{n};")]
        prologue.extend(f"    (void)&v{n};" for n in range(4))
        # The paired input adds the checked subscript and the loaded key.
        types = ["uint64_t"] * (41 if arity == 1 else 43)
        types[2] = "uint8_t"
        prologue.extend(grouped_locals(code, 4, types))
        if setup.splitlines() != prologue + ["    v4 = UINT64_C(0);"]:
            raise ValueError("unknown setup before the runtime-shift map")
    return name, wrapper[0]


def lift(wrapper, arity, definition):
    lines = wrapper.splitlines()
    if lines[1:3] != [SIZE, "    uintptr_t d = (uintptr_t)out;"]:
        raise ValueError("missing exact size overflow guard or destination conversion")
    slots = ["True"] * arity
    middle = iter(lines[3:-3])
    for address, check in zip(middle, middle, strict=True):
        condition = re.fullmatch(DISTANCE, check)
        if not condition:
            raise ValueError(f"unsupported byte-distance comparison: {check}")
        slot, scaled = condition.groups()
        index = int(slot)
        source = "in" if arity == 1 else f"in[{slot}]"
        if (index >= arity or slots[index] != "True"
                or address != f"    uintptr_t s{slot} = (uintptr_t){source};"):
            raise ValueError(f"wrong source slot: {address}")
        s = f"source {slot}"
        bytes_ = "count * 8" if scaled else "count"
        slots[index] = f"¬ (d ≠ {s} ∧ (if d > {s} then d - {s} else {s} - d) < {bytes_})"
    predicates = ["¬ (count > BitVec.allOnes 64 / 8)", *slots]
    return (f"def {definition} (count d : BitVec 64) (source : Fin {arity} → BitVec 64) : Prop :=\n"
            f"  {' ∧ '.join(predicates)}\n")


def run_lean(root, cases):
    subprocess.run(["lake", "build", "--wfail", "Makoto.NativeLoops"], cwd=FORMAL, check=True)
    tools = [subprocess.check_output(["lake", "env", "which", tool], cwd=FORMAL, text=True).strip()
             for tool in ("lean", "leanchecker")]
    imports = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(root), imports)))
    local = root / "audit"
    local.mkdir()

    def compile_unit(name):
        path = local / f"{name}.lean"
        return output([tools[0], "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path],
                      cwd=root, env=env)

    for name in ("ParallelChunkWords", "ParallelGuards"):
        (local / f"{name}.lean").write_bytes((HERE / f"{name}.lean").read_bytes())
    code, log = compile_unit("ParallelChunkWords")
    if code:
        raise RuntimeError(log)
    for title, scalar, pair in cases:
        source = local / "ParallelGuardSource.lean"
        source.write_text("import Std\nnamespace Makoto.NativeLoops.GuardAudit.Source\n"
                          + lift(scalar, 1, "scalar") + lift(pair, 2, "paired") + "end Source\n")
        code, log = compile_unit("ParallelGuardSource")
        if code:
            raise RuntimeError(log)
        code, log = compile_unit("ParallelGuards")
        if title != "production":
            if not code or re.search(r"ParallelGuards\.lean:\d+:\d+: error", log) is None:
                raise RuntimeError(f"expected {title} proof to fail: {log}")
            print(f"Lean rejected {title}", flush=True)
        else:
            if code:
                raise RuntimeError(log)
            subprocess.run([tools[1], "audit.ParallelGuards"], cwd=root, env=env, check=True)
            print("Lean accepted and independently replayed both emitted map guards", flush=True)


C_PREFIX = r"""
#include <limits.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
_Static_assert(CHAR_BIT == 8 && sizeof(uint64_t) == 8 && sizeof(size_t) == 8
               && UINTPTR_MAX == SIZE_MAX, "expected the flat 64-bit target");
typedef void (*range_fn)(void *, const void *, size_t, size_t, const uint64_t *);
static void capture(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {
    (void)out; (void)in; (void)first; (void)count; (void)args;
}
#define scalar_chunk capture
#define paired_chunk capture
static int calls;
static void mk_parallel_apply(void *out, const void *in, size_t count, size_t grain,
                             const uint64_t *args, range_fn callback) {
    (void)out; (void)in; (void)count; (void)grain; (void)args; (void)callback;
    ++calls;
}
"""

C_CASES = r"""
static void check(int result, int expected) {
    if (result != expected || calls != expected) exit(1);
    calls = 0;
}

int main(void) {
    uint64_t lanes[24] = {0};
    uint64_t *out = lanes + 8;
    const uint64_t *inputs[] = {lanes, out + 4};
    check(scalar(out, out, 4, NULL), 1);
    check(scalar(out, out + 4, 4, NULL), 1);
    check(scalar(out, out - 4, 4, NULL), 1);
    check(scalar(out, out + 1, 4, NULL), 0);
    check(scalar(out, out - 1, 4, NULL), 0);
    check(scalar(out, out, SIZE_MAX / 8 + 1, NULL), 0);
    check(paired(out, inputs, 4, NULL), 1);
    inputs[1] = out;
    check(paired(out, inputs, 4, NULL), 1);
    inputs[1] = out + 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[1] = out - 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[1] = lanes;
    inputs[0] = out + 1;
    check(paired(out, inputs, 4, NULL), 0);
    inputs[0] = out;
    check(paired(out, inputs, SIZE_MAX / 8 + 1, NULL), 0);
}
"""


def run_c(root, cases, scalar_name, pair_name):
    source = root / "guards.c"
    program = root / "guards"
    for title, scalar, pair in cases:
        source.write_text(C_PREFIX + scalar.replace(scalar_name, "scalar") + "\n"
                          + pair.replace(pair_name, "paired") + "\n" + C_CASES)
        subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", source, "-o", program],
                       check=True)
        code, log = output([program])
        if code != (0 if title == "production" else 1):
            raise RuntimeError(f"unexpected compiled C result for {title}: {code}: {log}")
        print(f"Compiled C {'accepted' if code == 0 else 'rejected'} {title}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--makotoc", type=Path, help="use a selected compiler executable")
    options = parser.parse_args()
    # Also pin the source emitter, since an explicit compiler may come from an archive.
    emitter = EMITTER.read_text()
    for snippet in ("for n in 0..self.inputs {", 'format!("in[{n}]")',
                    '"    if (count > SIZE_MAX / sizeof({ty})) return 0;"',
                    '"    if (d != s{n} && (d > s{n} ? d - s{n} : s{n} - d) < count * sizeof({ty})) return 0;"'):
        if snippet not in emitter:
            raise ValueError(f"expected C guard template: {snippet}")
    with tempfile.TemporaryDirectory(prefix="makoto-parallel-guards-") as folder:
        root = Path(folder)
        tool = compiler(options.makotoc)
        scalar_name, scalar = extract(emit(tool, root / "scalar", 1), 1)
        pair_name, pair = extract(emit(tool, root / "pair", 2), 2)
        second = ("    uintptr_t s1 = (uintptr_t)in[1];\n"
                  "    if (d != s1 && (d > s1 ? d - s1 : s1 - d) < count * sizeof(uint64_t)) return 0;\n")
        cases = [
            ("production", scalar, pair),
            ("missing second-input check", scalar, changed(pair, second, "")),
            ("displaced overlap admitted by an element-count comparison",
             changed(scalar, "< count * sizeof(uint64_t)", "< count"), pair),
        ]
        run_lean(root, cases)
        run_c(root, cases, scalar_name, pair_name)


if __name__ == "__main__":
    main()
