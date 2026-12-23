"""Check the reviewed byte reservation model against the kvstore process helpers.

The standalone compiler emits the helper definitions into process.c. Check
the exact reviewed bodies before compiling those bodies with allocation
instrumentation. Exercise the interpreter's checked-add decision separately.
ByteReserve.lean and WideReserve.lean give the corresponding proofs.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

import wide_reserve

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LIMIT = 1 << 62
U64 = (1 << 64) - 1

# Review each changed fragment against ByteReserve.lean before updating it.
PINS = {
    "process helpers": "9da94c7776f12af90aba172234b874f74ec3cd06dbba083c649497bd5a2d32c3",
    "growth sites": "ac858948d4ab48a606bb307e3eac7f8246a9eddb4a2f1eb583623fbb6139e0c1",
    "vector lowering": "f686b268bec096ede9eb754505757b273ec70c59a3cbf7b71e5a88f6552ba908",
    "interpreter": "63572fba50085c0bfbbb353d20f6f604877f7d77d60aa1ad5f6f5048fb905fec",
    # BigInt and BigUint are 16 bytes with alignment 8, a word and a pointer.
    # layout_cases.py measures the same C type and proves the Lean leaf. The
    # strides of bytes and of every other element are unchanged.
    "layout": "537baa845b3d525a940e6742d5b87f3f406e504f76dbc306d31422eb5e0b7965",
    "wide model": "1508e5fbac8c29a7d19d1de57604f860852e4e3a8e246c2fd44db24090a7c31f",
    # Both the position override and the configured policy return one
    # Boolean after the same increment, as required by ByteReserve.interp.
    "allocation counter": "175bcf8054e178d43b72a61a9393d664825c8d5a5e513bb11e26e3e81687b1bb",
    "intrinsic contract": "c2effadaa2ee5b87ff43f689e21c71f03d9ca7a54ad639cdaaaf806fde79cfc7",
    "Lean model": "610f9593c76b90b03d37c785cee94f2d9399b8657184b3ce2c0118e61c4d6a29",
}


def review(name, data):
    digest = hashlib.sha256(data.encode("utf-8")).hexdigest()
    if digest != PINS[name]:
        raise ValueError(f"review changed {name} for ByteReserve.lean ({digest})")


def section(source, start, end):
    if source.count(start) != 1:
        raise ValueError(f"expected exactly one {start!r}")
    before, sep, _ = source[source.index(start):].partition(end)
    if not sep:
        raise ValueError(f"missing {end!r} after {start!r}")
    return before


def fragments(process):
    cgen = ROOT / "crates/makoto-cgen/src"
    interp = ROOT / "crates/makoto-interp/src"
    c = process.read_bytes().decode("utf-8")
    templates = (cgen / "tasks.rs").read_text(encoding="utf-8")
    # Only the three process-heap helpers are compiled below. In particular,
    # exclude the library realloc and the external host runtime.
    parts = []
    for name in ("PROCESS_ALLOC", "PROCESS_REALLOC", "VEC_GROW"):
        start = f'const {name}: &str = r#"'
        expected = section(templates, start, '"#;')[len(start):]
        declaration = expected.split("(", 1)[0]
        emitted = section(c, declaration, "\n}\n") + "\n}\n"
        if emitted != expected:
            raise ValueError(f"generated {name} differs from its template")
        parts.append(emitted)
    helpers = "".join(parts)
    review("process helpers", helpers)
    lines = c.splitlines()
    calls = ["\n".join(lines[i - 1:i + 2]) for i, row in enumerate(lines)
             if " = mk_vec_grow(" in row]
    # Five byte-vector sites and one wider bucket-entry site. The latter
    # is inventoried to catch type drift but outside the byte theorem.
    if c.count("mk_vec_grow(") != 7 or sum("sizeof(uint8_t)" in s for s in calls) != 5:
        raise ValueError("unexpected kvstore process growth sites")
    review("growth sites", "\n".join(calls))
    emit = (cgen / "emit_02.rs").read_text(encoding="utf-8")
    review("vector lowering", section(emit, "            VecNew => {", "            VecPush => {"))
    builtin = (interp / "builtins.rs").read_text(encoding="utf-8")
    limit = section(builtin, "const RESERVE_LIMIT:", "\n")
    body = section(builtin, "            HeapOp::VecTryReserve => {", "            HeapOp::VecPush => {")
    review("interpreter", limit + "\n" + body)
    review("layout", (interp / "layout.rs").read_text(encoding="utf-8").partition("#[cfg(test)]")[0])
    machine = (interp / "exec.rs").read_text(encoding="utf-8")
    counter = section(machine, "    pub(crate) fn allocate(", "\n    }\n")
    review("allocation counter", counter)
    scheduler = (interp / "sched.rs").read_text(encoding="utf-8")
    rng = section(scheduler, "pub(crate) struct SplitMix64(", "\n}\n")
    spec = (ROOT / "std/intrinsics.spec.mkt").read_text(encoding="utf-8")
    review("intrinsic contract", section(spec, "pub fn vec_try_reserve<", "\npub fn vec_push<"))
    for file, pin in (("ByteReserve.lean", "Lean model"), ("WideReserve.lean", "wide model")):
        lean = (HERE / file).read_text(encoding="utf-8")
        review(pin, "\n".join(re.findall(r"^(?:abbrev|structure|inductive|def) .*?(?=\n\n)", lean, re.S | re.M)))
    decision = section(body, "let limit = stride.map_or(", "\n                Value::Bool(ok)")
    return helpers, limit, decision, counter + "\n    }", rng + "\n}"


def cases():
    # Fast path, exact fit, doubling, larger requests and both outcomes
    # of an actual small allocation, including an empty sentinel pointer.
    for cap in range(17):
        for length in range(cap + 1):
            for n in range(41):
                for fail in (0, 1):
                    yield length, cap, n, fail
    # On synthetic headers never grant an allocation, so a huge request
    # cannot reach the system allocator or access nonexistent old storage.
    half = LIMIT // 2
    for cap in (0, 1, half - 1, half, half + 1, LIMIT - 1, LIMIT, LIMIT + 1, U64):
        for length in sorted({0, min(1, cap), cap // 2, cap}):
            for n in sorted({0, 1, cap - length, min(cap - length + 1, U64),
                             max(0, LIMIT - length), max(0, LIMIT + 1 - length),
                             U64 - length, U64}):
                yield length, cap, n, 1


def expected(length, cap, n, fail):
    # Unbounded mathematical integers, independent of both guard orders.
    want = length + n
    request = 0
    if cap < want <= LIMIT:
        request = max(want, 2 * cap if 2 * cap <= LIMIT else 0)
    success = want <= cap or (request != 0 and not fail)
    return int(success), request if success and request else cap, request


# Input rows contain the old header, requested increment, fault, expected
# flag, final capacity and bytes sent to calloc (zero means no call).
C_HARNESS = r"""
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(size_t) == 8, "64-bit process required");
static uint8_t old[16], *fresh;
static uint64_t requested, copied;
static unsigned attempts, copies, frees, fail, invalid;

static void *observe_alloc(size_t count, size_t size) {
    requested = size;
    if (count != 1 || ++attempts != 1 || !size) { invalid = 1; return NULL; }
    if (fail || size > 64) return NULL;
    fresh = calloc(1, size);
    if (!fresh) abort();
    return fresh;
}
static void *observe_copy(void *dst, const void *src, size_t size) {
    ++copies;
    copied = size;
    if (src != old || dst != fresh || size > sizeof old || size > requested) {
        invalid = 1;
        return dst;
    }
    return memcpy(dst, src, size);
}
// Keep old storage for comparison. Only an actual old block may be freed.
static void observe_free(void *p) {
    ++frees;
    if (p != old) invalid = 1;
}

#undef calloc
#undef memcpy
#undef free
#define calloc observe_alloc
#define memcpy observe_copy
#define free observe_free
@HELPERS@
#undef calloc
#undef memcpy
#undef free

typedef void *(*grow)(void *, uint64_t, uint64_t *, uint64_t, uint64_t, uint64_t, uint8_t *);
static grow const variants[] = { @FUNCTIONS@ };
#define COUNT (sizeof variants / sizeof variants[0])

int main(void) {
    uint64_t len, cap, n, after, bytes;
    unsigned result;
    size_t rows = 0, errors[COUNT] = {0};
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %u %u %"SCNu64" %"SCNu64,
                 &len, &cap, &n, &fail, &result, &after, &bytes) == 7) {
        ++rows;
        for (size_t i = 0; i < COUNT; ++i) {
            for (size_t j = 0; j < sizeof old; ++j) old[j] = (uint8_t)(j + 1);
            attempts = copies = frees = invalid = 0;
            requested = copied = 0;
            fresh = NULL;
            uint8_t ok = 2;
            uint64_t actual = cap;
            void *ptr = variants[i](old, len, &actual, n, sizeof(uint8_t), _Alignof(uint8_t), &ok);
            unsigned grew = result && bytes != 0, moved = grew && cap != 0;
            int bad = invalid || actual != after || ok != result || requested != bytes ||
                attempts != (bytes != 0) || copies != moved || frees != moved ||
                copied != (moved ? cap : 0) || ptr != (grew ? fresh : old);
            for (size_t j = 0; j < sizeof old; ++j) bad |= old[j] != j + 1;
            if (grew && !bad) {
                if (!fresh || after > 64) return 2;
                for (size_t j = 0; j < after; ++j) bad |= fresh[j] != (j < cap ? j + 1 : 0);
            }
            errors[i] += !!bad;
            free(fresh);
        }
    }
    printf("%zu", rows);
    for (size_t i = 0; i < COUNT; ++i) printf(" %zu", errors[i]);
    puts("");
    return 0;
}
"""

# Compile the original checked_add match, capacity write and allocation
# counter. The slot adapter represents only the one vector header.
RUST_HARNESS = r"""
use std::io::{self, BufRead};
@LIMIT@
@RNG@
type Header = (u64, u64);
fn val_mut(params: &mut [Header], k: usize) -> Option<&mut Header> { params.get_mut(k) }
fn vec_mut(v: &mut Header) -> Option<(&mut u64, &mut u64)> { Some((&mut v.0, &mut v.1)) }

pub enum AllocFailure { Never, At(u64), Seed(u64) }
struct Machine {
    alloc_failure: AllocFailure,
    failure_positions: Option<&'static [u64]>,
    alloc_rng: SplitMix64,
    allocations: u64,
}
impl Machine {
    fn new(alloc_failure: AllocFailure, failure_positions: Option<&'static [u64]>) -> Self {
        Self { alloc_failure, failure_positions, alloc_rng: SplitMix64::new(0), allocations: 0 }
    }
@COUNTER@
    fn run(&mut self, params: &mut [Header], n: u64, stride: Option<u64>) -> Option<bool> {
        let (len, cap) = params[0];
        @DECISION@
        Some(ok)
    }
}
fn main() {
    // The override fails attempts 0 and 2 and permits 1 despite At(1).
    // Neither a size refusal nor a fit consumes the next failure.
    let mut seq = Machine::new(AllocFailure::At(1), Some(&[0, 2]));
    let mut vector = [(1, 1)];
    for (n, ok, cap, attempts) in [
        (u64::MAX, false, 1, 0), (1, false, 1, 1), (1, true, 2, 2),
        (1, true, 2, 2), (RESERVE_LIMIT, false, 2, 2), (2, false, 2, 3),
    ] {
        let result = seq.run(&mut vector, n, Some(1));
        assert_eq!((result, vector[0], seq.allocations), (Some(ok), (1, cap), attempts));
    }
    let mut rows = 0;
    for row in io::stdin().lock().lines() {
        let row = row.unwrap();
        let a: Vec<u64> = row.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let mut header = [(a[0], a[1])];
        let policy = if a[3] != 0 { AllocFailure::At(0) } else { AllocFailure::Never };
        let mut machine = Machine::new(policy, None);
        let stride = (a[7] != 0).then_some(a[7]);
        let ok = machine.run(&mut header, a[2], stride).unwrap();
        assert_eq!((ok, header[0], machine.allocations), (a[4] != 0, (a[0], a[5]), u64::from(a[6] != 0)));
        rows += 1;
    }
    println!("{}", rows);
}
"""

MUTATIONS = (
    ("n <= *cap - len", "len + n <= *cap"),       # wrapping addition
    ("n > limit - len", "n >= limit - len"),      # inclusive limit
    ("*cap ? ptr : 0", "ptr"),                    # free the empty sentinel
    ("? old_size :", "? old_size - 1 :"),         # lose the last byte
    ("if (!grown) return ptr;", "if (!grown) { *cap = next; return ptr; }"),
)


def c_probe(helpers):
    implementations = [helpers]
    functions = ["mk_vec_grow"]
    for i, (before, after) in enumerate(MUTATIONS):
        if helpers.count(before) != 1:
            raise ValueError(f"missing unique mutation anchor {before!r}")
        tag = f"changed{i}_"
        implementations.append(helpers.replace(before, after).replace("mk_", tag))
        functions.append(tag + "vec_grow")
    return C_HARNESS.replace("@HELPERS@", "\n".join(implementations)).replace("@FUNCTIONS@", ", ".join(functions))


def wide_rows():
    for width, length, cap, add, deny in wide_reserve.cases():
        # The interpreter stores a logical capacity. Also grant every
        # synthetic large allocation to check the exact doubling fallback.
        for fail in ([1, 0] if deny and cap > 16 else [deny]):
            result = wide_reserve.expected(width, length, cap, add, fail)
            yield " ".join(map(str, (length, cap, add, fail, *result, width)))
    # A zero marker denotes a type whose padded size overflowed u64.
    yield "0 0 0 0 1 0 0 0"
    yield "0 0 1 0 0 0 0 0"


def compare(path):
    helpers, limit, decision, counter, rng = fragments(path)
    rows = [" ".join(map(str, (*case, *expected(*case)))) for case in cases()]
    data = "\n".join(rows) + "\n"
    with tempfile.TemporaryDirectory(prefix="byte-reserve-") as tmp:
        work = Path(tmp)
        (work / "growth.c").write_text(c_probe(helpers), encoding="utf-8")
        rust = RUST_HARNESS.replace("@LIMIT@", limit).replace("@DECISION@", decision)
        rust = rust.replace("@COUNTER@", counter).replace("@RNG@", rng)
        (work / "decision.rs").write_text(rust, encoding="utf-8")
        subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        "growth.c", "-o", "growth"], cwd=work, check=True)
        subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "decision.rs", "-o", "decision"],
                       cwd=work, check=True)
        c = subprocess.check_output([work / "growth"], cwd=work, input=data, text=True)
        wide = list(wide_rows())
        rust_data = "\n".join([*(row + " 1" for row in rows), *wide]) + "\n"
        rust = subprocess.check_output([work / "decision"], cwd=work, input=rust_data, text=True)
    count, errors, *mutants = map(int, c.split())
    if count != len(rows) or int(rust) != count + len(wide) or errors:
        raise ValueError(f"incomplete byte reservation comparison or {errors} mismatched C outcomes")
    if len(mutants) != len(MUTATIONS) or not all(mutants):
        raise ValueError(f"missed a changed vector growth helper: {mutants}")
    print(f"Checked {count} byte reservation cases against process C and the Rust decision. "
          f"Rejected {len(mutants)} changed C helpers. Checked {len(wide)} additional Rust layout cases.", flush=True)


def check(work):
    compare(work / "process.c")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Path, required=True, metavar="FILE")
    compare(parser.parse_args().c)
