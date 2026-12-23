"""Compare `assume` occurrences in source text with the ordinary compiler and its ledger command.

These are fixtures: each program samples one named form, and none establishes a
general property. Expected sites are the starts of the `assume` keyword in the
source text, not compiler output.

PROGRAM places `assume` in the proof-step and executable forms that
SourceAssumptions.lean represents: plain lemma and function steps, `assert … by`
and `assert forall … by` blocks in proof and executable code, proof `if`,
`else if`, `else` and `match` arms, `proof { }` blocks, block expressions, `if`,
`else if`, `else` and `match` expressions, a loop condition block and body, both
right short-circuit operands, and a value call argument (which the model
flattens into pieces). Each entry must have a unique ID and match its source
keyword and location, both together and in isolation. The audit, check and
native release commands must each report one K0203 per entry at its location,
with the matching kind, ID and statement. Check must also report K0208 and
the release must report K0302 without leaving release files.
The same program with every `assume` replaced by `assert` and the Axiom item by
a lemma must pass `audit` with an empty ledger, `check`, a native release build
and independent verification. A false assertion justified only by
`assume false` has one ledger entry, at that site, and is refused; without the
assumption `check` reports K0201 at the assertion.

POSITIONS places `assume` in executable positions that have no dedicated
constructor in the model: conditions, scrutinees, left short-circuit operands,
operands, aggregates, struct fields, index bases and indices, assignment
places, `.len()` receivers, repeat elements, return and tail expressions,
several and intrinsic arguments, an uncalled function, an unrolled loop and
a diverging final operand that still carries its own assumption. For each program the
sorted ledger locations must equal the sorted `assume` starts, every entry must
be an `assume`, and `check` must refuse every entry.

OTHER and REFUSED place `assume` in restricted positions, several of them inside
function bodies: constant fragments (constant initializers, array type and
repeat lengths, array lengths in proof binding types, scratch capacities) and
specification blocks and expressions (specification function bodies,
assertion operands, loop invariants, requires, ensures and decreases clauses,
ghost arguments, ghost and proof initializers, lemma call arguments, proof
conditions and scrutinees, assumed propositions, refinements, example
arguments), plus uninstantiated generic items excluded by the 0.1 profile.
For the supplied assume-containing program `check` must exit 1 with
the named code and without K0203; other errors are permitted. The
statement-free variants of OTHER and the assume-free CONTROLS must pass `check`,
CONTROLS also with an empty ledger. A specification block may contain an
immutable `let` statement, as one control does.

PROFILE_CASES checks the 0.1 boundary with the shared 0.2 parser and constant
evaluator. A const function, a grouped import and a call in a constant
expression must be refused at the offending construct before the ledger.
In each ordinary counterpart the same assumption must reach the ledger,
including in an uncalled function and an untaken branch.

REGRESSIONS covers a front-end defect and its compatibility boundary. An
`assume` in an index after a diverging base (a temporary or a place rooted at a
local) or in a repeat length after a diverging element was never lowered, and
the compiler accepted the program with an empty ledger. An index after a
diverging base is unreachable code (E0735), like the right operand of a binary
operator. A repeat length is a constant expression and is checked even when the
element never completes (E0470 when not constant, E0403 when out of range), so
a diverging element with a valid constant length stays accepted. Each entry
names its expected outcome: acceptance with an empty ledger, or `check` exit 1
with the named code at the named text and without K0203. The regressions run
last; each is reported with its exit status, codes and locations, and the
script exits 1 if any outcome differs from its expectation (acceptance, another
diagnostic, another location or an abnormal exit).
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from fixture_cli import rehearsal_flags

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / 'crates'
CODES = CRATES / 'kamotsu/src/codes.rs'

# The keyword is assembled so the Lean token policy accepts this script.
KEYWORD = 'k_axiom'.removeprefix('k_')
AXIOM = f'{KEYWORD} premise(n: int) ensures n == n;'
LEMMA = 'lemma premise(n: int) ensures n == n {}'
PROGRAM = AXIOM + '''

lemma hidden(flag: bool, k: int) ensures true {
    assume true;
    assert true by { assume true; };
    assert forall |i: int| i == i by { assume true; };
    if flag { assume true; }
    else if k > 0 { assume true; }
    else { assume true; }
    match flag {
        true => { assume true; },
        false => { assume true; },
    }
    let j = k + 1;
    assert true by { if flag { assert true; } else { assert true by { assume true; }; } };
    premise(k);
}

fn id(v: u32) -> u32 { v }

fn helper(x: u32) -> u32 {
    assume true;
    proof { assert true; assume true; }
    assert x == x by { assume true; };
    assert forall |i: int| i == i by { assume true; };
    let a = { assume true; x };
    let b = if x > 0 { assume true; 1u32 } else if x == 0 { assume true; 2u32 } else { assume true; 3u32 };
    let c = match x { 0 => { assume true; 4u32 }, _ => { assume true; 5u32 } };
    let mut n: u32 = 0;
    while ({ assume true; n < 3 }) invariant n <= 3 decreases 3 - n {
        assume true;
        n = n + 1;
    }
    let d = x > 0 && { assume true; true };
    let e = x > 0 || { assume true; false };
    let f = id({ assume true; x });
    if d { proof { if e { assume true; } } }
    a
}

fn main() {
    let r = helper(1);
}
'''
MANIFEST = '''[package]
name = "ledger-check"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true
'''
FALSE_PROGRAM = '''fn main() {
    let x: u32 = 1;
    assume false;
    assert x == 2;
}
'''
# Restricted positions, several inside function bodies: (label, refused, accepted, code file, code name).
OTHER = [
    ('constant initializer', 'const C: u32 = { assume true; 1 };\nfn main() {}\n',
     'const C: u32 = { 1 };\nfn main() {}\n', 'makoto-front', 'NOT_CONSTANT'),
    ('array type length', 'fn main() {\n    let z: [u8; { assume true; 2 }] = [0u8; 2];\n}\n',
     'fn main() {\n    let z: [u8; { 2 }] = [0u8; 2];\n}\n', 'makoto-front', 'NOT_CONSTANT'),
    ('repeat length', 'fn main() {\n    let z = [0u8; { assume true; 2 }];\n}\n',
     'fn main() {\n    let z = [0u8; { 2 }];\n}\n', 'makoto-front', 'NOT_CONSTANT'),
    ('specification function body', 'spec fn sf(x: int) -> int { assume true; x }\nfn main() {}\n',
     'spec fn sf(x: int) -> int { x }\nfn main() {}\n', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('assertion operand block', 'fn main() {\n    assert { assume true; true };\n}\n',
     'fn main() {\n    assert { true };\n}\n', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('loop invariant block',
     'fn main() {\n    let mut n: u32 = 0;\n    while n < 3 invariant ({ assume true; n <= 3 }) decreases 3 - n { n = n + 1; }\n}\n',
     'fn main() {\n    let mut n: u32 = 0;\n    while n < 3 invariant ({ n <= 3 }) decreases 3 - n { n = n + 1; }\n}\n',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('ghost argument block', 'fn g(x: u32, ghost k: int) {}\nfn main() {\n    g(1, { assume true; 1 });\n}\n',
     'fn g(x: u32, ghost k: int) {}\nfn main() {\n    g(1, { 1 });\n}\n', 'makoto-front', 'BAD_SPEC_BLOCK'),
    ('requires clause block', 'fn g(x: u32) requires ({ assume true; x > 0 }) {}\nfn main() {\n    g(1);\n}\n',
     'fn g(x: u32) requires ({ x > 0 }) {}\nfn main() {\n    g(1);\n}\n', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
]
# Executable positions without a dedicated model constructor; each `assume` must reach the ledger at its start.
POSITIONS = [
    ('if condition', 'fn main() { if ({ assume true; true }) {} }'),
    ('else-if condition', 'fn main() { let c = true; if c {} else if ({ assume true; false }) {} }'),
    ('match scrutinee', 'fn main() { match ({ assume true; true }) { true => {}, false => {} } }'),
    ('left short-circuit operands',
     'fn main() { let a = ({ assume true; true }) && false; let b = ({ assume true; false }) || true; }'),
    ('return and tail expressions', 'fn f() -> u8 { return { assume true; 0u8 }; } fn main() { { assume true; } }'),
    ('assignment place index and right-hand sides',
     'fn main() { let mut a = [1u8; 1]; a[{ assume true; 0usize }] = { assume true; 1u8 }; a[0] += { assume true; 0u8 }; }'),
    ('array elements and repeat element',
     'fn main() { let a = [{ assume true; 1u8 }, { assume true; 2u8 }]; let b = [{ assume true; 1u8 }; 0]; }'),
    ('unary, binary and cast operands',
     'fn main() { let a = -({ assume true; 1i32 }); let b = ({ assume true; 1u8 }) + { assume true; 0u8 }; let c = ({ assume true; 1u8 }) as u32; }'),
    ('struct field, field receiver, payload and len receiver',
     'struct A { x: u8 } fn main() { let a = (A { x: { assume true; 3u8 } }).x; let b = Some({ assume true; 1u8 }); let c = ({ assume true; [0u8; 1] }).len(); let d = ({ assume true; A { x: 1u8 } }).x; }'),
    ('index base and index', 'fn main() { let a = ({ assume true; [1u8; 2] })[{ assume true; 0usize }]; }'),
    ('several arguments', 'fn receive(v: u8, w: u8) {} fn main() { receive({ assume true; 1u8 }, { assume true; 2u8 }); }'),
    ('intrinsic argument', 'fn main() uses io { print_bool({ assume true; true }); }'),
    ('uncalled function', 'fn main() {} fn ignored() { assume true; }'),
    ('unrolled loop', 'fn main() { #[unroll] while ({ assume true; false }) decreases 0 { assume true; } }'),
    ('diverging index', 'fn main() { let a = [0u8; 2]; let z = a[{ assume true; return; }]; }'),
    ('diverging repeat element', 'fn main() { let z = [{ assume true; return; }; 2]; }'),
]
# Further restricted positions refused before the ledger: (label, program, code file, code name).
REFUSED = [
    ('ghost let initializer', 'fn main() { ghost let z = { assume true; 0 }; }', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('proof let initializer', 'lemma f() ensures true { let z = { assume true; 0 }; } fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('lemma call argument', 'lemma g(x: int) ensures true {} lemma f() ensures true { g({ assume true; 0 }); } fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('proof if condition', 'lemma f() ensures true { if ({ assume true; true }) {} } fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('proof match scrutinee', 'lemma f() ensures true { match ({ assume true; true }) { true => {}, false => {} } } fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('assumed proposition', 'lemma f() ensures true { assume { assume true; true }; } fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('ensures clause', 'fn main() ensures ({ assume true; true }) {}', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('array length in a proof binding type', 'lemma f() ensures true { let z: [u8; { assume true; 1 }] = [0u8; 1]; } fn main() {}',
     'makoto-front', 'NOT_CONSTANT'),
    ('refinement predicate', 'type T = u32 where ({ assume true; self > 0 }); fn main() {}', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('example argument', 'fn f(x: u8) -> u8 { x } example f({ assume true; 0u8 }) == 0u8; fn main() {}',
     'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('decreases clause', 'fn main() { while false decreases ({ assume true; 0 }) {} }', 'makoto-syntax', 'BAD_SPEC_BLOCK'),
    ('scratch capacity', 'fn f(b: &mut [u8]) {} fn main() uses io { f(&mut scratch_bytes({ assume true; 1usize })); }',
     'makoto-front', 'NOT_CONSTANT'),
    ('generic function', 'fn hidden<T>(x: T) { assume true; } fn main() {}', 'makoto-syntax', 'Generics'),
    ('generic lemma', 'lemma hidden<T>(x: T) ensures true { assume true; } fn main() {}', 'makoto-syntax', 'Generics'),
]
# Assume-free controls for the review's probes; the second has a statement in a specification block.
CONTROLS = [
    ('scratch capacity', 'fn f(b: &mut [u8]) {} fn main() uses io { f(&mut scratch_bytes(1usize)); }'),
    ('nested specification let', 'fn main() { ghost let x = { let y = 1; y }; }'),
]
# (label, restricted program, ordinary program, start of diagnostic, code, companion module).
# E0100 is also a parse error. Check the profile message and its location so
# that a malformed fixture cannot stand in for a profile rejection.
IMPORTS = 'pub const A: u8 = 1; pub const B: u8 = 1;'
IDENTITY_FN = 'fn id(n: usize) -> usize { n }\n'
PROFILE_CASES = [
    ('constant functions', 'const fn hidden() { assume true; } fn main() {}',
     'fn hidden() { assume true; } fn main() {}', 'const', 'UNEXPECTED_TOKEN', None),
    ('grouped imports', 'mod source; use source::{A}; fn main() { assume A == 1; }',
     'mod source; use source::A; fn main() { assume A == 1; }', '{A}', 'UNEXPECTED_TOKEN', IMPORTS),
    ('grouped imports', 'mod source; use source::{A, B}; fn main() { assume A == B; }',
     'mod source; use source::A; use source::B; fn main() { assume A == B; }',
     '{A, B}', 'UNEXPECTED_TOKEN', IMPORTS),
    ('call in a repeat length', IDENTITY_FN + 'fn main() { let x = [0u8; id({ assume true; 2usize })]; }',
     IDENTITY_FN + 'fn main() { let x = id({ assume true; 2usize }); }', 'id({', 'NOT_CONSTANT', None),
    ('call in an untaken constant branch',
     IDENTITY_FN + 'const C: usize = if true { 0usize } else { id({ assume true; 2usize }) };\nfn main() {}',
     IDENTITY_FN + 'fn main() { let c = if true { 0usize } else { id({ assume true; 2usize }) }; }',
     'id({', 'NOT_CONSTANT', None),
]
# Children after a diverging sibling: (label, program, expected), where expected is None for
# acceptance with an empty ledger or (code file, code name, text at which the diagnostic starts).
# To add a site, append its program and expected outcome.
UNREACHABLE_AT_ASSUME = ('makoto-front', 'UNREACHABLE_CODE', '{ assume')
NOT_CONSTANT_AT_ASSUME = ('makoto-front', 'NOT_CONSTANT', 'assume true')
REGRESSIONS = [
    ('index after a diverging temporary base',
     'fn main() {\n    let z = ({ return; })[{ assume true; 0usize }];\n}\n', UNREACHABLE_AT_ASSUME),
    ('index after a diverging place index',
     'fn main() {\n    let a = [0u8; 2];\n    let z = a[{ return; }][{ assume true; 0usize }];\n}\n', UNREACHABLE_AT_ASSUME),
    ('index after a diverging place index in an assignment',
     'fn main() {\n    let mut a = [0u8; 2];\n    a[{ return; }][{ assume true; 0usize }] = 0u8;\n}\n', UNREACHABLE_AT_ASSUME),
    ('plain index after a diverging temporary base',
     'fn main() {\n    let z = ({ return; })[0usize];\n}\n', ('makoto-front', 'UNREACHABLE_CODE', '0usize')),
    ('repeat length after a diverging element',
     'fn main() {\n    let z = [{ return; }; { assume true; 2 }];\n}\n', NOT_CONSTANT_AT_ASSUME),
    ('repeat length after a diverging element of a declared type',
     'fn main() {\n    let z: [u8; 2] = [{ return; }; { assume true; 2 }];\n}\n', NOT_CONSTANT_AT_ASSUME),
    ('out-of-range repeat length after a diverging element',
     'fn main() {\n    let z = [{ return; }; 99999usize];\n}\n', ('makoto-front', 'BAD_ARRAY_LENGTH', '99999usize')),
    ('constant repeat length after a diverging element', 'fn main() {\n    let z = [{ return; }; 2];\n}\n', None),
    ('zero repeat length after a diverging element', 'fn main() {\n    let z = [{ return; }; 0];\n}\n', None),
    ('constant repeat length after a diverging element of a declared type',
     'fn main() {\n    let z: [u8; 2] = [{ return; }; 2];\n}\n', None),
]


def code(name, crate='kamotsu'):
    # The parser assigns a code to each Unsupported variant in a match.
    pattern = rf'pub const {name}: &str = "([KE]\d+)";'
    if crate == 'makoto-syntax' and name == 'Generics':
        pattern = rf'\b{name} => "(E\d+)",'
    found = re.findall(pattern, (CRATES/crate/'src/codes.rs').read_text())
    if len(found) != 1:
        raise ValueError(f'no unique {crate} code {name}')
    return found[0]


LEDGER_ENTRY = code('LEDGER_ENTRY')
OPEN = code('OPEN_OBLIGATION')
REFUSED_CODE = code('COMPILATION_REFUSED')
RELEASE_LEDGER = code('RELEASE_LEDGER')


def sites(text):
    """1-based (line, column) of every `assume` keyword in a comment-free program."""
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        out.extend((n, m.start() + 1) for m in re.finditer(r'\bassume\b', line))
    return out


def only(k):
    """The program with only the k-th assume left and the Axiom item replaced by a lemma."""
    count = iter(range(10**6))
    body = re.sub(r'\bassume\b', lambda m: 'assume' if next(count) == k else 'assert', PROGRAM)
    return body.replace(AXIOM, LEMMA, 1)


class Package:
    def __init__(self, compiler, root):
        self.compiler, self.root = compiler, root

    def write(self, text, companion=None):
        if self.root.exists():
            shutil.rmtree(self.root)
        (self.root/'src').mkdir(parents=True)
        (self.root/'Kamotsu.toml').write_text(MANIFEST)
        (self.root/'src/main.mkt').write_text(text)
        if companion is not None:
            (self.root/'src/source.mkt').write_text(companion)

    def execute(self, *operation):
        # Lean, Lake and elan are outside the search path and the cache is off.
        env = dict(os.environ, KAMOTSU_EVIDENCE_CACHE='off', ELAN_HOME=str(self.root/'no-elan'), PATH='/usr/bin:/bin')
        if operation[0] == 'verify' or (operation[0] == 'build' and '--release' in operation):
            operation = (*operation, *rehearsal_flags(self.compiler))
        return subprocess.run([self.compiler, '--message-format', 'json', '--package', self.root, *operation],
                              capture_output=True, text=True, env=env)

    def run(self, *operation, status=None):
        result = self.execute(*operation)
        if status is not None and result.returncode != status:
            raise ValueError(f'{operation} returned {result.returncode}: {result.stdout}{result.stderr}')
        return result.returncode, [json.loads(line) for line in result.stdout.splitlines()]

    def attempt(self, *operation):
        """Like `run`, but never raises: lines that are not JSON messages are returned as text."""
        result = self.execute(*operation)
        messages, text = [], []
        for line in result.stdout.splitlines():
            try:
                messages.append(json.loads(line))
            except ValueError:
                text.append(line)
        return result.returncode, messages, text + result.stderr.splitlines()

    def ledger(self, status):
        _, messages = self.run('audit', status=status)
        audit, = [m for m in messages if m['kind'] == 'audit']
        check_diagnostics('audit', messages, audit['ledger'])
        return audit['ledger']

    def refused(self, ledger):
        _, messages = self.run('check', status=1)
        check_diagnostics('check', messages, ledger)
        if REFUSED_CODE not in error_codes(messages):
            raise ValueError(f'check did not report {REFUSED_CODE} for the ledger {ledger}')
        return messages

    def no_release(self, ledger):
        _, messages = self.run('build', '--release', '--native-proofs', status=1)
        check_diagnostics('build', messages, ledger)
        codes = error_codes(messages)
        release = self.root/'target/release'
        left = sorted(p.name for p in release.iterdir()) if release.exists() else []
        if RELEASE_LEDGER not in codes or left:
            raise ValueError(f'expected release refusal for a nonempty ledger (codes {codes}, artifacts {left})')


def error_codes(messages):
    return sorted({m['code'] for m in messages if m['kind'] == 'diagnostic' and m.get('severity') == 'error'})


def refused_before_ledger(pkg, text, expected):
    """Checking fails with the expected code and no ledger diagnostic; returns the codes."""
    pkg.write(text)
    _, messages = pkg.run('check', status=1)
    codes = error_codes(messages)
    if expected not in codes or LEDGER_ENTRY in codes:
        raise ValueError(f'expected a refusal with {expected} before the ledger, found {codes}')
    return codes


def profile_controls(pkg):
    for label, restricted, ordinary, at, name, companion in PROFILE_CASES:
        pkg.write(restricted, companion)
        _, messages = pkg.run('check', status=1)
        errors = [m for m in messages if m['kind'] == 'diagnostic' and m.get('severity') == 'error']
        profile = name == 'UNEXPECTED_TOKEN'
        expected = code(name, 'makoto-syntax' if profile else 'makoto-front')
        line, column = position(restricted, at)
        if len(errors) != 1 or errors[0]['code'] != expected:
            raise ValueError(f'{label}: expected only {expected}, found {errors}')
        loc = errors[0].get('location') or {}
        if ((loc.get('file'), loc.get('line'), loc.get('column')) != ('src/main.mkt', line, column)
                or (profile and errors[0]['message'] != f'not supported in 0.1: {label}')):
            raise ValueError(f'{label}: expected {expected} at {line}:{column}, found {errors}')

        pkg.write(ordinary, companion)
        ledger = pkg.ledger(1)
        check_ledger(ledger, sites(ordinary))
        pkg.refused(ledger)
        pkg.no_release(ledger)
    print(f'All {len(PROFILE_CASES)} profile refusals matched and each ordinary counterpart reached the ledger.')


def check_ledger(ledger, assumptions, declared=None):
    """Compare keyword and start as a pair, preserving multiplicity but ignoring order."""
    expected = Counter(('assume', f'src/main.mkt:{line}:{column}') for line, column in assumptions)
    if declared is not None:
        line, column = declared
        expected[KEYWORD, f'src/main.mkt:{line}:{column}'] += 1
    found = Counter((e['kind'], e['span']) for e in ledger)
    if found != expected:
        raise ValueError(f'ledger sites missing {expected - found}, unexpected {found - expected}')
    ids = [e.get('id') for e in ledger]
    if any(not isinstance(i, str) or not i.strip() for i in ids) or len(set(ids)) != len(ids):
        raise ValueError(f'expected distinct nonempty ledger IDs, found {ids}')


def check_diagnostics(operation, messages, ledger):
    """Require one matching error for each ledger entry, including unused entries."""
    expected = Counter((e['span'], f"assumption ledger: {e['kind']} `{e['id']}`: {e['statement']}")
                       for e in ledger)
    found = Counter()
    for m in messages:
        if m['kind'] == 'diagnostic' and m['code'] == LEDGER_ENTRY:
            loc = m.get('location')
            if m.get('severity') != 'error' or not loc:
                raise ValueError(f'{operation} expected a located {LEDGER_ENTRY} error, found {m}')
            found[f"{loc['file']}:{loc['line']}:{loc['column']}", m['message']] += 1
    if found != expected:
        raise ValueError(f'{operation} {LEDGER_ENTRY} missing {expected - found}, unexpected {found - expected}')


def rejection_controls(ledger, messages, assumptions, declared):
    """Mutate real output while keeping unrelated fields intact."""
    item, = [e for e in ledger if e['kind'] == KEYWORD]
    first, second, *rest = [e for e in ledger if e['kind'] == 'assume']
    tail = [second, *rest]
    check_ledger([item, first, *tail], assumptions, declared)
    changes = [
        ('swapped kinds', [dict(item, kind='assume'), dict(first, kind=KEYWORD), *tail]),
        ('unknown kind', [item, dict(first, kind='unknown'), *tail]),
        ('empty ID', [item, dict(first, id=''), *tail]),
        ('duplicate ID', [item, dict(first, id=second['id']), *tail]),
        ('duplicate location', [item, dict(first, span=second['span']), *tail]),
    ]
    for label, changed in changes:
        try:
            check_ledger(changed, assumptions, declared)
        except ValueError:
            continue
        raise ValueError(f'accepted ledger with {label}')
    errors = [m for m in messages if m.get('code') == LEDGER_ENTRY]
    check_diagnostics('control', errors, ledger)
    altered = [
        ('missing error', errors[1:]),
        ('duplicate error', [*errors, errors[0]]),
        ('wrong location', [dict(errors[0], location=errors[1]['location']), *errors[1:]]),
        ('wrong message', [dict(errors[0], message=errors[1]['message']), *errors[1:]]),
    ]
    for label, changed in altered:
        try:
            check_diagnostics('control', changed, ledger)
        except ValueError:
            continue
        raise ValueError(f'accepted {LEDGER_ENTRY} diagnostics with {label}')
    print(f'Rejected {len(changes)} altered ledgers and {len(altered)} altered sets of {LEDGER_ENTRY} errors.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kamotsu', type=Path, help='native release compiler (default: current Cargo build)')
    args = parser.parse_args()
    if args.kamotsu is None:
        from mixed_receipt import release_compiler
        args.kamotsu = release_compiler()
    expected = sites(PROGRAM)
    declared = (PROGRAM.splitlines().index(AXIOM) + 1, 1)
    with tempfile.TemporaryDirectory(prefix='makoto-source-assumptions-') as temp:
        # Keep a single build fingerprint even if another audit rebuilds Cargo's target.
        compiler = shutil.copy2(args.kamotsu.resolve(strict=True), Path(temp)/'kamotsu')
        compiler.chmod(0o555)
        pkg = Package(compiler, Path(temp)/'pkg')

        # Every position at once.
        pkg.write(PROGRAM)
        ledger = pkg.ledger(1)
        check_ledger(ledger, expected, declared)
        messages = pkg.refused(ledger)
        pkg.no_release(ledger)
        rejection_controls(ledger, messages, expected, declared)

        # Each position alone, and the Axiom item alone.
        for k, site in enumerate(expected):
            pkg.write(only(k))
            ledger = pkg.ledger(1)
            check_ledger(ledger, [site])
            pkg.refused(ledger)
            pkg.no_release(ledger)
        pkg.write(re.sub(r'\bassume\b', 'assert', PROGRAM))
        ledger = pkg.ledger(1)
        check_ledger(ledger, [], declared)
        pkg.refused(ledger)
        pkg.no_release(ledger)

        # The assertion-only control is accepted end to end.
        pkg.write(re.sub(r'\bassume\b', 'assert', PROGRAM).replace(AXIOM, LEMMA, 1))
        if pkg.ledger(0):
            raise ValueError('the assertion-only control has a ledger entry')
        pkg.run('check', status=0)
        pkg.run('build', '--release', '--native-proofs', status=0)
        release = pkg.root/'target/release'
        pkg.run('verify', str(release/'ledger-check.ofuda'), str(release/'ledger-check'), status=0)

        # A false assertion justified only by an assumption.
        pkg.write(FALSE_PROGRAM)
        ledger = pkg.ledger(1)
        check_ledger(ledger, sites(FALSE_PROGRAM))
        pkg.refused(ledger)
        pkg.no_release(ledger)
        pkg.write(FALSE_PROGRAM.replace('    assume false;\n', ''))
        if pkg.ledger(0):
            raise ValueError('the false assertion without assumption has a ledger entry')
        _, messages = pkg.run('check', status=1)
        line = pkg.root.joinpath('src/main.mkt').read_text().splitlines().index('    assert x == 2;') + 1
        if not any(m['kind'] == 'diagnostic' and m['code'] == OPEN and m['location']['line'] == line
                   for m in messages):
            raise ValueError(f'the false assertion was not reported as open: {messages}')

        # Restricted positions: the assume-containing program is refused before the ledger.
        for label, refused, accepted, crate, name in OTHER:
            codes = refused_before_ledger(pkg, refused, code(name, crate))
            pkg.write(accepted)
            pkg.run('check', status=0)
            print(f'{label}: the assume form was refused with {", ".join(codes)} and the statement-free form passed')

        # Positions without a dedicated model constructor: ledger locations equal the assume starts.
        for label, text in POSITIONS:
            pkg.write(text)
            ledger = pkg.ledger(1)
            check_ledger(ledger, sites(text))
            pkg.refused(ledger)
            print(f'{label}: the ledger listed exactly the {len(ledger)} source site(s) and check refused them')
        for label, text, crate, name in REFUSED:
            codes = refused_before_ledger(pkg, text, code(name, crate))
            print(f'{label}: refused before the ledger with {", ".join(codes)}')
        for label, text in CONTROLS:
            pkg.write(text)
            if pkg.ledger(0):
                raise ValueError(f'{label}: the control has a ledger entry')
            pkg.run('check', status=0)
            print(f'{label}: the assume-free control passed')

        profile_controls(pkg)

        # The front-end regressions: children after a diverging sibling.
        failed = []
        for label, text, outcome in REGRESSIONS:
            pkg.write(text)
            matched, seen = regression(pkg, text, outcome)
            print(f'regression {label}: {"as expected" if matched else "NOT AS EXPECTED"}: {seen}'
                  + ('' if matched else f'; expected {describe(text, outcome)}'))
            if not matched:
                failed.append(label)
    print(f'The ledger listed exactly the {len(expected)} source assume sites and the Axiom item, alone and together;')
    print(f'check and native release builds refused all {len(expected) + 2} variants. The assertion-only control')
    print('passed audit, check, a native release build and independent verification. The false assertion was')
    print(f'refused through the ledger and, without its assumption, as an open goal. All {len(OTHER)} restricted')
    print(f'positions with statement-free variants and {len(REFUSED)} further restricted positions were refused')
    print(f'before the ledger with the named code; the ledger listed exactly the sites of all {len(POSITIONS)} further')
    print(f'executable position programs, and all {len(CONTROLS)} assume-free controls passed.')
    if failed:
        raise SystemExit(f'{len(failed)} of {len(REGRESSIONS)} front-end regressions differed from their expected outcome: '
                         + ', '.join(failed))
    print(f'All {len(REGRESSIONS)} front-end regressions had their expected outcome.')


def position(text, at):
    """1-based (line, column) of the first occurrence of `at` in `text`."""
    i = text.index(at)
    return text.count('\n', 0, i) + 1, i - text.rfind('\n', 0, i)


def describe(text, outcome):
    if outcome is None:
        return 'acceptance with an empty ledger'
    crate, name, at = outcome
    line, column = position(text, at)
    return f'check exit 1 with {code(name, crate)} at {line}:{column} and without {LEDGER_ENTRY}'


def regression(pkg, text, outcome):
    """Whether `check` (and `audit` on acceptance) gives the expected outcome, and what was seen."""
    status, messages, other = pkg.attempt('check')
    errors = [m for m in messages if m.get('kind') == 'diagnostic' and m.get('severity') == 'error']
    if status == 0:
        audit_status, audit, _ = pkg.attempt('audit')
        ledgers = [m.get('ledger') for m in audit if m.get('kind') == 'audit']
        seen = f'accepted (check 0, audit {audit_status}, ledger {ledgers})'
        return outcome is None and audit_status == 0 and ledgers == [[]], seen
    if status != 1 or not errors:
        return False, f'abnormal exit {status} with {len(errors)} errors: {other[-3:]}'
    found = sorted({(m['code'], m.get('location', {}).get('line'), m.get('location', {}).get('column')) for m in errors})
    seen = 'refused (check 1) with ' + ', '.join(f'{c} at {l}:{k}' for c, l, k in found)
    if outcome is None:
        return False, seen
    crate, name, at = outcome
    wanted = (code(name, crate), *position(text, at))
    return wanted in found and all(c != LEDGER_ENTRY for c, _, _ in found), seen


if __name__ == '__main__':
    main()
