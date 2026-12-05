"""Extract the compiler's C dispatch plan, then check it in Lean and in compiled C."""

import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent
SOURCE = HERE.parents[2] / "crates/makoto-cgen/src/parallel.c"
EMITTER = SOURCE.with_name("parallel_loops.rs")
MODULES = ("ParallelChunkWords", "ParallelMap", "ParallelDispatch")


def extract(source, emitter):
    # Anchor the complete supported function bodies. A new computation, effect,
    # callback, pointer expression or branch must get an explicit interpretation.
    text = re.sub(r"/\*.*?\*/", "", source, flags=re.S)
    text = re.sub(r"\s+", "", text)
    names = r"(first|count)"
    arith = r"([-+*/%])"
    cmp = r"(>=|<=|>|<)"
    shape = (
        r"#include<string.h>#ifdefined\(__APPLE__\)#include<dispatch/dispatch.h>#endif"
        r"typedefvoid\(\*mk_range_fn\)\(void\*,constvoid\*,size_t,size_t,constuint64_t\*\);"
        r"#ifdefined\(__APPLE__\)typedefstruct\{void\*out;constvoid\*in;size_tcount,chunks;"
        r"constuint64_t\*args;mk_range_fnkernel;\}mk_parallel_job;"
        r"staticvoidmk_parallel_chunk\(void\*context,size_tchunk\)\{"
        r"constmk_parallel_job\*job=context;"
        rf"size_tquotient=job->count{arith}job->chunks;"
        rf"size_tremainder=job->count{arith}job->chunks;"
        rf"size_tfirst=chunk([*/%])quotient([-+])\(chunk{cmp}remainder\?chunk:remainder\);"
        rf"size_tcount=quotient{arith}\(chunk{cmp}remainder\);"
        rf"job->kernel\(job->out,job->in,{names},{names},job->args\);\}}#endif"
        r"staticinlinevoidmk_parallel_apply\(void\*out,constvoid\*in,size_tcount,size_tgrain,"
        r"constuint64_t\*args,mk_range_fnkernel\)\{#ifdefined\(__APPLE__\)"
        rf"size_tchunks=count{arith}grain;if\(chunks{cmp}(\d+)\)\{{"
        rf"if\(chunks{cmp}(\d+)\)chunks=(\d+);"
        r"mk_parallel_jobjob=\{out,in,count,chunks,args,kernel\};"
        r"dispatch_apply_f\(chunks,DISPATCH_APPLY_AUTO,&job,mk_parallel_chunk\);return;\}"
        r"#else\(void\)grain;#endifkernel\(out,in,(0|count),(0|count),args\);\}"
    )
    parsed = re.fullmatch(shape, text)
    if not parsed:
        raise ValueError("unsupported production C dispatch layout")
    (div, mod, mul, offset_add, offset_cmp, count_add, count_cmp, first, length,
     grain_div, threshold_cmp, threshold, cap_cmp, cap, clamp, scalar_first, scalar_count) = parsed.groups()
    rust = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", emitter))
    grain = re.search(
        r"fngrain\(&self\)->Option<usize>\{letAction::Map\(steps\)=&self.actionelse"
        r"\{returnNone;\};\(steps.len\(\)(>=|<=|>|<)(\d+)\).then\(\|\|([0-9_]+)_usize"
        r"\.div_ceil\(steps\.len\(\)\)\.max\(([0-9_]+)\)\)\}", rust,
    )
    transferred = (
        'ifletSome(grain)=self.grain(){writeln!(output,'
        '"mk_parallel_apply(out,in,count,{grain},args,{name}_chunk);"'
        ').unwrap();}'
    )
    if not grain or rust.count(transferred) != 1:
        raise ValueError("unsupported Rust grain rule or generated dispatch call")
    gate, steps, work, minimum = grain.groups()
    scalar_arg = "count" if "count" in (scalar_first, scalar_count) else "_count"
    return f"""/- Generated from parallel.c and parallel_loops.rs by parallel_dispatch.py. -/
import Std
namespace Makoto.NativeLoops.DispatchAudit.Source

def worker {{width : Nat}} (total workers index : BitVec width) : BitVec width × BitVec width :=
  let quotient := total {div} workers
  let remainder := total {mod} workers
  let first := (index {mul} quotient) {offset_add} (if index {offset_cmp} remainder then index else remainder)
  let count := quotient {count_add} (if index {count_cmp} remainder then 1 else 0)
  ({first}, {length})

def scalar ({scalar_arg} : BitVec 64) : BitVec 64 × BitVec 64 := ({scalar_first}, {scalar_count})

def grain (isMap : Bool) (steps : Nat) : Option Nat :=
  if isMap then
    if steps {gate} {steps} then
      let cost := {work}
      some (max (cost / steps + if cost % steps = 0 then 0 else 1) {minimum})
    else none
  else none

def dispatch (apple : Bool) (count grain : BitVec 64) : Option (BitVec 64) :=
  let chunks := count {grain_div} grain
  if apple then
    if chunks {threshold_cmp} {threshold} then
      some (if chunks {cap_cmp} {cap} then {clamp} else chunks)
    else none
  else none

end Makoto.NativeLoops.DispatchAudit.Source
"""


def output(argv, **options):
    run = subprocess.run(argv, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         **options)
    return run.returncode, run.stdout


def run_lean(source, emitter, mutations):
    subprocess.run(["lake", "build", "--wfail", "Makoto.NativeLoops"], cwd=FORMAL, check=True)
    lean = subprocess.check_output(["lake", "env", "which", "lean"], text=True, cwd=FORMAL).strip()
    checker = subprocess.check_output(["lake", "env", "which", "leanchecker"], text=True,
                                      cwd=FORMAL).strip()
    imports = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True,
                                      cwd=FORMAL).strip()
    with tempfile.TemporaryDirectory(prefix="makoto-dispatch-proof-") as where:
        root = Path(where)
        local = root / "audit"
        local.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((where, imports)))

        def compile_unit(name):
            path = local / f"{name}.lean"
            return output([lean, "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path],
                          cwd=root, env=env)

        for name in MODULES:
            (local / (name + ".lean")).write_text((HERE / (name + ".lean")).read_text())
        for name in MODULES[:-1]:
            code, log = compile_unit(name)
            if code:
                raise RuntimeError(log)
        for title, candidate, rust in [("production", source, emitter), *mutations]:
            (local / "ParallelDispatchSource.lean").write_text(extract(candidate, rust))
            code, log = compile_unit("ParallelDispatchSource")
            if code:
                raise RuntimeError(log)
            code, log = compile_unit("ParallelDispatch")
            if title != "production":
                if not code or re.search(r"ParallelDispatch\.lean:\d+:\d+: error", log) is None:
                    raise RuntimeError(f"expected {title} proof to fail: {log}")
                print(f"Lean rejected {title}", flush=True)
                continue
            if code:
                raise RuntimeError(log)
            subprocess.run([checker, "audit.ParallelDispatch"], cwd=root, env=env, check=True)
            print("Lean accepted and independently replayed the production dispatch proof", flush=True)


def changed(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"expected one production mutation site: {before}")
    return source.replace(before, after)


DISPATCH_STUB = """
#include <assert.h>
static size_t workers_seen;
#define DISPATCH_APPLY_AUTO ((void *)0)
static void dispatch_apply_f(size_t workers, void *queue, void *context,
                             void (*callback)(void *, size_t)) {
    assert(queue == DISPATCH_APPLY_AUTO);
    assert(workers >= 4 && workers <= 32);
    workers_seen = workers;
    for (size_t i = workers; i > 0; --i) callback(context, i - 1);
}
"""

HARNESS = """
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include "parallel.c"

static size_t calls;
static size_t expected_end;
static uint64_t destination;
static const uint64_t source = 42;
static const uint64_t arguments[] = {43, 44};

static void capture(void *out, const void *in, size_t first, size_t count,
                    const uint64_t *args) {
    assert(out == &destination && in == &source && args == arguments);
    assert(first <= expected_end && count == expected_end - first);
    ++calls;
    expected_end = first;
}

static void check(size_t count, size_t grain) {
    calls = 0;
    expected_end = count;
#if defined(__APPLE__)
    workers_seen = 0;
    size_t quotient = count / grain;
    size_t expected_workers = quotient < 4 ? 0 : quotient > 32 ? 32 : quotient;
#endif
    mk_parallel_apply(&destination, &source, count, grain, arguments, capture);
    assert(expected_end == 0);
#if defined(__APPLE__)
    assert(workers_seen == expected_workers);
    assert(calls == (expected_workers ? expected_workers : 1));
#else
    assert(calls == 1);
#endif
}

int main(void) {
    for (size_t count = 0; count < 97; ++count)
        for (size_t grain = 1; grain < 34; ++grain) check(count, grain);
    check(SIZE_MAX, 1);
    check(SIZE_MAX, 2);
    check(SIZE_MAX, SIZE_MAX / 4);
    check(SIZE_MAX, SIZE_MAX);
}
"""


def run_c(source, mutations):
    with tempfile.TemporaryDirectory(prefix="makoto-dispatch-c-") as where:
        root = Path(where)
        stub = root / "dispatch"
        stub.mkdir()
        (stub / "dispatch.h").write_text(DISPATCH_STUB)
        (root / "harness.c").write_text(HARNESS)
        runner = root / "test"
        # Use the actual dispatch arm with a stub that deliberately reverses
        # callback order, and also the non-Apple scalar arm.
        for platform, candidates in (("-D__APPLE__=1", [("production", source), *mutations]),
                                     ("-U__APPLE__", [("scalar production", source)])):
            for name, candidate in candidates:
                (root / "parallel.c").write_text(candidate)
                subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", platform,
                                "-I", root, root / "harness.c", "-o", runner], check=True)
                code, log = output([runner], cwd=root)
                expected = name not in ("production", "scalar production")
                if (code != 0) != expected:
                    raise RuntimeError(f"unexpected compiled C result for {name}: {log}")
                print(f"Compiled C {'rejected' if expected else 'accepted'} {name}", flush=True)


def main():
    source = SOURCE.read_text()
    emitter = EMITTER.read_text()
    mutations = [(name, changed(source, before, after)) for name, before, after in (
        ("zero-worker dispatch", "chunks >= 4", "chunks >= 0"),
        ("incorrect worker clamp", "chunks = 32;", "chunks = 31;"),
        ("wrong remainder computation", "remainder = job->count % job->chunks",
         "remainder = job->count / job->chunks"),
        ("swapped callback interval", "job->in, first, count, job->args",
         "job->in, count, first, job->args"),
        ("empty scalar fallback", "kernel(out, in, 0, count, args)", "kernel(out, in, 0, 0, args)"),
    )]
    lean_mutations = [(name, candidate, emitter) for name, candidate in mutations]
    lean_mutations.append(("zero-step grain admission", source,
                           changed(emitter, "steps.len() >= 16", "steps.len() >= 0")))
    run_lean(source, emitter, lean_mutations)
    run_c(source, mutations)


if __name__ == "__main__":
    main()
