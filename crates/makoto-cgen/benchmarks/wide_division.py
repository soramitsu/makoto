#!/usr/bin/env python3
"""Measure unsigned 128-bit quotient and remainder helpers on macOS or Linux.

Run python3 -B crates/makoto-cgen/benchmarks/wide_division.py > division.json
with the self-hosted Makoto seed, Clang and nm. Use --seed PATH for another seed.
Use --report division.json to recompute paired medians without executing the benchmark.
Pass --seed with --report to also check the recorded compiler digest.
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
DRIVER = HERE / 'wide_division.mkt'
BASE = 'c725d934048fc088a6abff28280133fb6ae94e19b6f45e3d193855b1580240d6'
HELPERS = {'previous': '008a7b1d03b73a55afd86edb83abef77929e411ce0d4f96037a31b962033afe2',
           'current': '1079932e359429326ed12ac4a87f9b0c59f4c207c67b7ed3154d22dbfe745497'}
LEGACY_DRIVER = '0a5795b126b505714384842b828dbf1fd86129051f590c75983f6c45a0f276d9'
FLAGS = ['-std=c11', '-O3', '-fwrapv', '-fno-strict-aliasing', '-Wall', '-Wextra', '-Werror']
# Give the seed's two record fields the same C names as the fixture fields
# so the anonymous structs are compatible across translation units.
DRIVER_FLAGS = ['-std=c11', '-O3', '-Werror=return-type', '-fno-strict-aliasing',
                '-Dfield_quotient=quotient', '-Dfield_remainder=remainder']
MODES = {'unit-quotient', '128/32', '128/128', '128/64', '64/64', '96/64', 'mixed'}
CLOCKS = ('thread_cpu_ns', 'elapsed_ns')


def helper_source(name):
    """Load the original emitted C, including the exact audited wrapper."""
    digest = HELPERS[name]
    source = (HERE / f'wide_division_{name}.c').read_bytes()
    if sha256(source).hexdigest() != digest:
        raise ValueError(f'changed {name} division fixture')
    c = source.decode('ascii')
    # Keep checking for drift while the old emitter is still in the checkout.
    emitter = HERE.parent / 'src/int128.rs'
    if name == 'current' and emitter.is_file():
        pattern = r'static inline mk_u128 mk_w_(?:u?div(?:rem)?|quotient|rem)\(.*?^\}'
        if re.findall(pattern, emitter.read_text(), re.M | re.S) != re.findall(pattern, c, re.M | re.S):
            raise ValueError('division fixture differs from the emitter')
    return c


def compile_helper(work, name):
    c = helper_source(name)
    (work / f'{name}.c').write_text(c)
    check_output(['clang', *FLAGS, '-c', f'{name}.c'], cwd=work)
    imports = check_output(['nm', '-u', f'{name}.o'], cwd=work, text=True)
    if imports.strip():
        raise ValueError(f'unexpected {name} helper dependencies: {imports}')
    return sha256(c.encode()).hexdigest()


def bind_host(program):
    """Bind only the two host hooks in the temporary seed output."""
    # The seed names symbols by source position. Require exactly the expected
    # by-value record layout and signatures before linking the C objects.
    def unique(pattern, label):
        matches = list(re.finditer(pattern, program, re.M))
        if len(matches) != 1:
            raise ValueError(f'expected exactly one {label} in the Makoto seed output')
        return matches[0]

    record = unique(r'typedef struct \{\nm_u128 field_quotient;\nm_u128 field_remainder;\n'
                    r'\} (m_record_\d+) ;', 'two-word Pair layout')[1]
    division = unique(rf'^{record} (f_\d+_divide)\(m_u128 v_a, m_u128 v_b\);$', 'divide prototype')[1]
    hooks = unique(
        rf'^{record} (f_\d+_host_pair)\(m_usize v_kernel, m_u128 v_a, m_u128 v_b\) \{{[^{{}}]*\}}\n'
        r'm_u64 (f_\d+_host_ns)\(m_bool v_thread_cpu\) \{[^{}]*\}$', 'pair and clock binding site')
    # Keep the function table in a separate object, opaque to the optimizer.
    pair, clock = hooks.groups()
    bridge = f"""extern {record} (*const kernels[3])(m_u128, m_u128);
extern m_u64 clock_ns(m_bool);
#define {pair}(k, a, b) kernels[k](a, b)
#define {clock}(cpu) clock_ns(cpu)"""
    return program[:hooks.start()] + bridge + program[hooks.end():], division


def run(work, seed):
    hashes = {name: compile_helper(work, name) for name in HELPERS}
    seed = seed.resolve(strict=True)
    seed_digest = sha256(seed.read_bytes()).hexdigest()
    driver = DRIVER.read_bytes()
    program, division = bind_host(check_output([seed], input=driver).decode())
    (work / 'driver.c').write_text(program)
    (work / 'host.c').write_text("""#define _POSIX_C_SOURCE 200809L
#include <time.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 word;
typedef struct { word quotient, remainder; } pair;
extern pair previous(word, word), current(word, word), selfhost(word, word);
pair (*const kernels[3])(word, word) = {previous, current, selfhost};
uint64_t clock_ns(_Bool cpu) {
    struct timespec t;
    if (clock_gettime(cpu ? CLOCK_THREAD_CPUTIME_ID : CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
""")
    check_output(['clang', *FLAGS, f'-Dselfhost={division}', '-c', 'host.c'], cwd=work)
    check_output(['clang', *DRIVER_FLAGS, 'driver.c', 'previous.o', 'current.o', 'host.o',
                  '-o', 'divide'], cwd=work)
    samples = {}
    for line in check_output([work / 'divide'], text=True).splitlines():
        mode, trial, name, count, cpu, wall = line.split()
        samples.setdefault(mode, []).append({
            'trial': int(trial), 'name': name, 'pairs': int(count),
            'thread_cpu_ns': int(cpu), 'elapsed_ns': int(wall)})
    return {'platform': platform.platform(), 'baseline': BASE, 'c_sha256': hashes,
            'driver_sha256': sha256(driver).hexdigest(), 'c_flags': FLAGS, 'driver_flags': DRIVER_FLAGS,
            'clang': check_output(['clang', '--version'], text=True).splitlines()[0],
            'seed_sha256': seed_digest,
            'median_ns_per_pair': medians(samples), 'samples': samples}


def medians(samples, reference='selfhost'):
    kernels = ('previous', 'current', reference)
    times, seen = {}, set()
    if samples.keys() != MODES:
        raise ValueError('unexpected operand distributions')
    for mode, rows in samples.items():
        if len(rows) != 54:
            raise ValueError('unexpected sample count')
        for i, row in enumerate(rows):
            trial, pos = i // 3 + 1, i % 3
            kernel = kernels[(trial + (2 - pos if trial % 2 else pos)) % 3]
            if (type(row['trial']) is not int or row['trial'] != trial or row['name'] != kernel
                    or type(row['pairs']) is not int or row['pairs'] != 65536
                    or any(type(row[c]) is not int or not 0 < row[c] < 2**64 for c in CLOCKS)):
                raise ValueError(f'invalid {mode} trial {trial} or clock reading')
        block = tuple((r['thread_cpu_ns'], r['elapsed_ns']) for r in rows if r['name'] != 'previous')
        if block in seen:
            raise ValueError(f'repeated timings for {mode}')
        seen.add(block)
        times[mode] = {}
        for name in kernels:
            runs = [r for r in rows if r['name'] == name]
            times[mode][name] = {k: median(r[k] / r['pairs'] for r in runs) for k in CLOCKS}
    return times


def report(data, seed=None):
    """Check the recorded inputs and recompute statistics. Timing files are unsigned."""
    legacy = data['driver_sha256'] == LEGACY_DRIVER
    if legacy:
        reference, label = 'rust', 'Rust'
        valid_driver = data.get('rust_flags') == ['--edition=2021', '-O'] and 'driver_flags' not in data
    else:
        reference, label = 'selfhost', 'Self-hosted'
        valid_driver = (data['driver_sha256'] == sha256(DRIVER.read_bytes()).hexdigest()
                        and data.get('driver_flags') == DRIVER_FLAGS and 'rust_flags' not in data
                        and re.fullmatch('[0-9a-f]{64}', data.get('seed_sha256', '')))
    if (not valid_driver or data['baseline'] != BASE or data['c_flags'] != FLAGS
            or data['c_sha256'] != HELPERS):
        raise ValueError('different benchmark inputs')
    if seed is not None:
        if legacy:
            raise ValueError('historical report has no Makoto seed')
        if sha256(seed.read_bytes()).hexdigest() != data['seed_sha256']:
            raise ValueError('different Makoto seed')
    for name in HELPERS:
        helper_source(name)
    times = medians(data['samples'], reference)
    if times != data['median_ns_per_pair']:
        raise ValueError('recorded medians disagree with raw observations')
    current = 'Makoto' if legacy else 'Current helper'
    caption = ('Median CPU nanoseconds per pair and paired Rust/Makoto speedups. '
               'Wins count strictly faster Makoto trials.' if legacy else
               'Median CPU nanoseconds per pair. Each ratio divides self-hosted time by current '
               'helper time on paired trials. Wins count strictly faster current helper trials.')
    lines = [caption, '',
             f'| Inputs | Previous | {current} | {label} | CPU | Wins | Elapsed | Wins |',
             '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |']
    for mode, rows in data['samples'].items():
        cells = [mode, *(f"{times[mode][k]['thread_cpu_ns']:.2f}" for k in ('previous', 'current', reference))]
        for clock in CLOCKS:
            control = [r[clock] for r in rows if r['name'] == reference]
            helper = [r[clock] for r in rows if r['name'] == 'current']
            ratios = [r / m for r, m in zip(control, helper)]
            cells.extend([f'{median(ratios):.3f}×', f'{sum(r > m for r, m in zip(control, helper))}/18'])
        lines.append('| ' + ' | '.join(cells) + ' |')
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=Path, help='compiler for measurement or digest check during replay')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--report', type=Path)
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.report:
        print(report(json.loads(args.report.read_bytes()), args.seed))
    else:
        with TemporaryDirectory(prefix='makoto-wide-division-') as directory:
            work = Path(directory)
            if args.check:
                if args.seed:
                    parser.error('--check tests the C fixture and does not use a Makoto seed')
                compile_helper(work, 'current')
                check_output(['clang', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fno-wrapv',
                              '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-I', work,
                              HERE / 'wide_division_check.c', '-o', 'check'], cwd=work)
                print(check_output([work / 'check'], text=True), end='')
            else:
                print(json.dumps(run(work, args.seed or ROOT / 'target/toolchain/makoto-seed'), indent=2))
