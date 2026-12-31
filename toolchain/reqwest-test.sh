#!/bin/sh
# Check owned vector returns and byte projections with the unmodified
# HTTP client helper module and its companion.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${RQ_BYTES_SRC:-"$here/../libraries/reqwest/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reqwest.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# A caller can supply a prebuilt compiler using compile_checked. Otherwise
# reuse the bounded stdin driver with its entry switched at the call site.
if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

cp "$here/tests/reqwest.mkt" "$tmp/main.mkt"
cp "$src/rq_bytes.mkt" "$src/rq_bytes.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" rq_bytes > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/program.c"
run reqwest-bytes 0
"$checked" < "$tmp/input" > "$tmp/program.c"
run checked-reqwest-bytes 0

# Mutating the order of two equal-length fragments only in a disposable
# companion must trip the strict check. A length comparison would miss it.
sed 's/old(out)@\.concat(bytes@)/bytes@.concat(old(out)@)/' "$src/rq_bytes.spec.mkt" > "$tmp/rq_bytes.spec.mkt"
sh "$here/input.sh" "$tmp" rq_bytes | "$checked" > "$tmp/program.c"
run wrong-order 101

# Length-preserving changes to mutable slices require a true snapshot.
"$seed" > "$tmp/program.c" <<'MKT'
fn change(dst: &mut [u8]) ensures dst@ == old(dst)@ {
    dst[0] = 42;
}
fn main() {
    let mut a: [u8; 1] = [1];
    change(&mut a);
}
MKT
run changed-bytes 101

cat > "$tmp/append.mkt" <<'MKT'
fn empty() -> Vec<u8> uses alloc ensures result.len() == 0 { vec_new() }
fn append(out: &mut Vec<u8>, bytes: &[u8]) uses alloc
    ensures old(out)@.concat(old(bytes)@) == out@
    ensures bytes@ == old(bytes)@
    ensures bytes.len() > 0 ==> old(out)@ != out@
{
    assert vec_try_reserve(&mut out, bytes.len());
    assert vec_capacity(&out) >= out.len() + bytes.len();
    vec_extend_from_slice(&mut out, &bytes);
}
fn main() uses alloc {
    let mut v: Vec<u8> = empty();
    append(&mut v, b"");
    append(&mut v, b"ab");
    append(&mut v, b"c");
    assert v.len() == 3 && v[0] == 97 && v[2] == 99;
    v = vec_new();
    assert v.len() == 0;
    append(&mut v, b"d");
    assert v.len() == 1 && v[0] == 100;
}
MKT
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/append.mkt" > "$tmp/program.c"
    run append 0
done

"$seed" > "$tmp/program.c" <<'MKT'
fn wrong(src: &[u8]) -> Vec<u8> uses alloc ensures result@ == src@ {
    let mut v = vec_new();
    assert vec_try_reserve(&mut v, 1);
    vec_push(&mut v, 66);
    return v;
}
fn main() uses alloc { let v = wrong(b"A"); }
MKT
run wrong-return 101

reject copy 'fn main() uses alloc { let v = vec_new(); let w: Vec<u8> = v; }'
reject immutable-assignment 'fn main() uses alloc { let v = vec_new(); v = vec_new(); }'
reject by-value 'fn f(v: Vec<u8>) -> Vec<u8> uses alloc { v } fn main() {}'
reject escape 'fn f(v: &mut Vec<u8>) -> Vec<u8> uses alloc { v } fn main() {}'
# vec_new has no allocation effect. Reserving backing storage does.
printf '%s\n' 'fn f() -> Vec<u8> { vec_new() } fn main() {}' | "$seed" > "$tmp/program.c"
run empty-return 0
reject no-effect 'fn f() -> Vec<u8> { let mut v: Vec<u8> = vec_new(); let room = vec_try_reserve(&mut v, 1); v } fn main() {}'
reject missing-effect 'fn f() -> Vec<u8> uses alloc { vec_new() } fn main() { let v = f(); }'
reject bad-return 'fn f() -> Vec<u8> uses alloc { 0 } fn main() {}'
reject discarded 'fn f() -> Vec<u8> uses alloc { vec_new() } fn main() uses alloc { f(); }'
reject alias 'fn main() uses alloc { let mut v = vec_new(); vec_extend_from_slice(&mut v, &v); }'
reject non-vector 'fn f(s: &[u8]) -> usize { vec_capacity(&s) } fn main() {}'
reject capacity-shadow 'fn vec_capacity() -> usize { 1 } fn main() {}'
reject old-pre 'fn f(s: &[u8]) requires old(s)@ == s@ {} fn main() {}'
reject scalar-seq 'fn f(x: usize) ensures x@ == x@ {} fn main() {}'
reject scalar-result 'fn f(s: &[u8]) -> u8 ensures result@ == s@ { 0 } fn main() {}'
reject scalar-length 'fn f() -> u8 ensures result.len() == 1 { 1 } fn main() {}'
# Sequence projections are allowed inside assertions. Both modes
# must evaluate them, and neither may expose a ghost value at runtime.
for compiler in "$seed" "$checked"; do
    printf '%s\n' 'fn f(s: &[u8]) { assert s@ == s@; } fn main() { f(b"abc"); }' |
        "$compiler" > "$tmp/program.c"
    run body-seq 0
    printf '%s\n' 'fn f(s: &[u8]) { assert s@ != s@; } fn main() { f(b"abc"); }' |
        "$compiler" > "$tmp/program.c"
    run body-seq-false 101
    for stmt in 'let x = s@;' 'return s@;'; do
        code=0
        printf 'fn f(s: &[u8]) { %s } fn main() {}\n' "$stmt" |
            "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
        [ "$code" = 1 ] || exit 1
    done
done
reject concat-type 'fn f(s: &[u8], n: usize) ensures s@ == s@.concat(n@) {} fn main() {}'
reject concat-arity 'fn f(s: &[u8]) ensures s@ == s@.concat(s@,s@) {} fn main() {}'
echo 'Reqwest byte helpers, owned vector returns and sequence contract checks passed'
