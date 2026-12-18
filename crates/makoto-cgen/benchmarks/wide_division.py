#!/usr/bin/env python3
"""Measure unsigned 128-bit quotient and remainder helpers on macOS or Linux.

Run python3 -B crates/makoto-cgen/benchmarks/wide_division.py > division.json
from a trusted checkout with the prior commit, Clang, nm and rustc installed.
Use --report division.json to recompute paired medians without executing the benchmark.
Use --check to exercise both signs under address and undefined behavior sanitizers.
The comparisons cover the generated helpers in isolation, with runtime operands.
Division is variable-time. No constant-time guarantee is implied.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
from statistics import median
from subprocess import check_output
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = 'crates/makoto-cgen/src/int128.rs'
BASE = 'c725d934048fc088a6abff28280133fb6ae94e19b6f45e3d193855b1580240d6'
BASE_HELPER = '008a7b1d03b73a55afd86edb83abef77929e411ce0d4f96037a31b962033afe2'
FLAGS = ['-std=c11', '-O3', '-fwrapv', '-fno-strict-aliasing', '-Wall', '-Wextra', '-Werror']
MODES = {'unit-quotient', '128/32', '128/128', '128/64', '64/64', '96/64', 'mixed'}
KERNELS = ('previous', 'current', 'rust')
CLOCKS = ('thread_cpu_ns', 'elapsed_ns')


def helper_source(name, source):
    # Emit the pair of calls used by each revision's Div and Rem operations.
    if name == 'previous':
        names = ['udivrem', 'divrem']
        calls = 'mk_w_divrem(a, b, 0, 0), mk_w_divrem(a, b, 0, 1)'
    else:
        names = ['udiv', 'quotient', 'div', 'rem']
        calls = 'mk_w_div(a, b, 0), mk_w_rem(a, b, 0)'
    bodies = re.findall(r'static inline mk_u128 mk_w_(?:u?div(?:rem)?|quotient|rem)\(.*?^\}', source, re.M | re.S)
    if len(bodies) != len(names) or any(f'mk_w_{n}(' not in body.splitlines()[0] for n, body in zip(names, bodies)):
        raise ValueError('unexpected wide division helper layout')
    c = '#include <stdint.h>\ntypedef unsigned __int128 mk_u128;\n' + '\n'.join(bodies)
    c += f"""
typedef struct {{ mk_u128 quotient, remainder; }} pair;
pair {name}(mk_u128 a, mk_u128 b) {{
    return (pair){{{calls}}};
}}
"""
    return c


def compile_helper(work, name, source):
    c = helper_source(name, source)
    (work / f'{name}.c').write_text(c)
    check_output(['clang', *FLAGS, '-c', f'{name}.c'], cwd=work)
    imports = check_output(['nm', '-u', f'{name}.o'], cwd=work, text=True)
    if imports.strip():
        raise ValueError(f'unexpected {name} helper dependencies: {imports}')
    return sha256(c.encode()).hexdigest()


def run(work):
    prior = check_output(['git', 'show', f'{BASE}:{SOURCE}'], cwd=ROOT, text=True)
    hashes = {'previous': compile_helper(work, 'previous', prior),
              'current': compile_helper(work, 'current', (ROOT / SOURCE).read_text())}
    (work / 'clock.c').write_text("""#define _POSIX_C_SOURCE 200809L
#include <time.h>
#include <stdlib.h>
#include <stdint.h>
uint64_t thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
""")
    check_output(['clang', *FLAGS, '-c', 'clock.c'], cwd=work)
    driver = (HERE / 'wide_division.rs').read_bytes()
    (work / 'wide_division.rs').write_bytes(driver)
    check_output(['rustc', '--edition=2021', '-O', 'wide_division.rs',
                  '-Clink-arg=previous.o', '-Clink-arg=current.o', '-Clink-arg=clock.o',
                  '-o', 'divide'], cwd=work)
    samples = {}
    for line in check_output([work / 'divide'], text=True).splitlines():
        mode, trial, name, count, cpu, wall = line.split()
        samples.setdefault(mode, []).append({
            'trial': int(trial), 'name': name, 'pairs': int(count),
            'thread_cpu_ns': int(cpu), 'elapsed_ns': int(wall)})
    return {'platform': platform.platform(), 'baseline': BASE, 'c_sha256': hashes,
            'driver_sha256': sha256(driver).hexdigest(), 'c_flags': FLAGS, 'rust_flags': ['--edition=2021', '-O'],
            'clang': check_output(['clang', '--version'], text=True).splitlines()[0],
            'rustc': check_output(['rustc', '--version'], text=True).strip(),
            'median_ns_per_pair': medians(samples), 'samples': samples}


def medians(samples):
    times, seen = {}, set()
    if samples.keys() != MODES:
        raise ValueError('unexpected operand distributions')
    for mode, rows in samples.items():
        if len(rows) != 54:
            raise ValueError('unexpected sample count')
        for i, row in enumerate(rows):
            trial, pos = i // 3 + 1, i % 3
            kernel = KERNELS[(trial + (2 - pos if trial % 2 else pos)) % 3]
            if (type(row['trial']) is not int or row['trial'] != trial or row['name'] != kernel
                    or type(row['pairs']) is not int or row['pairs'] != 65536
                    or any(type(row[c]) is not int or not 0 < row[c] < 2**64 for c in CLOCKS)):
                raise ValueError(f'invalid {mode} trial {trial} or clock reading')
        block = tuple((r['thread_cpu_ns'], r['elapsed_ns']) for r in rows if r['name'] != 'previous')
        if block in seen:
            raise ValueError(f'repeated timings for {mode}')
        seen.add(block)
        times[mode] = {}
        for name in KERNELS:
            runs = [r for r in rows if r['name'] == name]
            times[mode][name] = {k: median(r[k] / r['pairs'] for r in runs) for k in CLOCKS}
    return times


def report(data):
    """Check the recorded inputs and recompute statistics. Timing files are unsigned."""
    current = helper_source('current', (ROOT / SOURCE).read_text())
    if (data['baseline'] != BASE or data['c_flags'] != FLAGS or data['rust_flags'] != ['--edition=2021', '-O']
            or data['c_sha256']['previous'] != BASE_HELPER
            or data['c_sha256']['current'] != sha256(current.encode()).hexdigest()
            or data['driver_sha256'] != sha256((HERE / 'wide_division.rs').read_bytes()).hexdigest()):
        raise ValueError('different benchmark inputs')
    times = medians(data['samples'])
    if times != data['median_ns_per_pair']:
        raise ValueError('recorded medians disagree with raw observations')
    lines = ['Median CPU nanoseconds per pair and paired Rust/Makoto speedups. '
             'Wins count strictly faster Makoto trials.', '',
             '| Inputs | Previous | Makoto | Rust | CPU | Wins | Elapsed | Wins |',
             '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |']
    for mode, rows in data['samples'].items():
        cells = [mode, *(f"{times[mode][k]['thread_cpu_ns']:.2f}" for k in KERNELS)]
        for clock in CLOCKS:
            rust = [r[clock] for r in rows if r['name'] == 'rust']
            makoto = [r[clock] for r in rows if r['name'] == 'current']
            ratios = [r / m for r, m in zip(rust, makoto)]
            cells.extend([f'{median(ratios):.3f}×', f'{sum(r > m for r, m in zip(rust, makoto))}/18'])
        lines.append('| ' + ' | '.join(cells) + ' |')
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--report', type=Path)
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.report:
        print(report(json.loads(args.report.read_bytes())))
    else:
        with TemporaryDirectory(prefix='makoto-wide-division-') as directory:
            work = Path(directory)
            if args.check:
                compile_helper(work, 'current', (ROOT / SOURCE).read_text())
                check_output(['clang', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fno-wrapv',
                              '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-I', work,
                              HERE / 'wide_division_check.c', '-o', 'check'], cwd=work)
                print(check_output([work / 'check'], text=True), end='')
            else:
                print(json.dumps(run(work), indent=2))
