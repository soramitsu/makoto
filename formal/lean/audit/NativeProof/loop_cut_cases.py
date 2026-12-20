"""Check the loop cut of the ordinary compiler on one accepted and several false programs.

The control keeps the locals `k` and `a` outside every loop modification and
asserts their values after the loop; the control must pass `check`, a native
release build and independent verification. Six variants write `k = 8` in one
position, so `assert k == 7` after the loop is false: in the body, in the then
branch and in the else branch of an `if`, in a `match` arm, in a nested loop,
and in the loop condition block. A seventh passes `a` to a `&mut` parameter
that writes `a[0] = 8`, so `assert a[0] == 7` is false. Each variant must have
an empty ledger and fail `check` with an open obligation at that assertion.
This observes that the compiler left the assertion open; it does not identify
which rule of the cut (LoopCut.lean) caused that outcome. Only the control is
built and verified.
"""
import argparse
from pathlib import Path
import shutil
import tempfile

from mixed_receipt import release_compiler
from source_assumption_cases import OPEN, Package

CONTROL = '''fn set(a: &mut [u32]) requires a.len() == 1 {
    a[0] = 8;
}

fn main() {
    let mut k: u32 = 7;
    let mut a: [u32; 1] = [7u32; 1];
    let mut n: u32 = 0;
    while HEAD invariant n <= 3 decreases 3 - n {
        n = n + 1;
        BODY
    }
    assert k == 7;
    assert a[0] == 7;
    assert n == 3;
}
'''
BODY = [
    ('loop body', 'k = 8;'),
    ('then branch', 'if n == 1 { k = 8; }'),
    ('else branch', 'if n > 5 { k = 7; } else { k = 8; }'),
    ('match arm', 'match n { 1 => { k = 8; }, _ => {} }'),
    ('nested loop', 'let mut j: u32 = 0;\n        while j < 1 invariant j <= 1 decreases 1 - j { k = 8; j = j + 1; }'),
]


def program(head='n < 3', body=''):
    return CONTROL.replace('HEAD', head).replace('BODY', body)


def refused_at(pkg, text, line_text):
    pkg.write(text)
    if pkg.ledger(0):
        raise ValueError('a loop variant has a ledger entry')
    _, messages = pkg.run('check', status=1)
    line = text.splitlines().index(line_text) + 1
    if not any(m['kind'] == 'diagnostic' and m['code'] == OPEN and m['location']['line'] == line for m in messages):
        raise ValueError(f'the false assertion `{line_text.strip()}` was not open: {messages}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kamotsu', type=Path, help='release compiler (default: current Cargo build)')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='makoto-loop-cut-') as temp:
        compiler = shutil.copy2((args.kamotsu or release_compiler()).resolve(strict=True), Path(temp)/'kamotsu')
        pkg = Package(compiler, Path(temp)/'pkg')
        pkg.write(program())
        if pkg.ledger(0):
            raise ValueError('the loop control has a ledger entry')
        pkg.run('check', status=0)
        pkg.run('build', '--release', '--native-proofs', status=0)
        release = pkg.root/'target/release'
        pkg.run('verify', str(release/'ledger-check.ofuda'), str(release/'ledger-check'), status=0)
        print('control: every assertion after the loop was proved; native release built and verified')
        for label, body in BODY:
            refused_at(pkg, program(body=body), '    assert k == 7;')
            print(f'{label}: `assert k == 7` after the loop was refused as open')
        refused_at(pkg, program(head='({ k = 8; n < 3 })'), '    assert k == 7;')
        print('loop condition block: `assert k == 7` after the loop was refused as open')
        refused_at(pkg, program(body='set(&mut a);'), '    assert a[0] == 7;')
        print('mutable argument: `assert a[0] == 7` after the loop was refused as open')
    print(f'The control was accepted and all {len(BODY) + 2} false variants were refused at the false assertion.')


if __name__ == '__main__':
    main()
