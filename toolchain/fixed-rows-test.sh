#!/bin/sh
# Exercise fixed Copy-record storage, reborrows, widths and closed examples.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Fixed record arrays failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
struct Pair { start: usize, end: usize }
const WIDTH: usize = 3;
fn line(start: usize) -> Pair uses io {
    print_uint(start as u64);
    Pair { start: start, end: start+1 }
}
fn fill(out: &mut [Pair; 3])
    ensures out[0].start == out[1].start
    ensures out.len() == old(out).len()
{
    out[0] = out[1];
}
fn route(out: &mut [Pair; WIDTH]) { fill(&mut out); }
fn first(x: &[Pair;3]) -> usize {
    let head: Pair = x[0];
    head.start
}
fn size(x: &[Pair]) -> usize { x.len() }
fn both(a: &[Pair;3], b: &mut [Pair;3]) { b[2] = a[0]; }
fn escape() -> [Pair;1] { let a: [Pair;1] = [Pair { start: 0, end: 1 };1]; a }
fn main() uses io {
    let copy: [Pair;1] = escape();
    assert copy[0].end == 1;
    let mut x: [Pair; WIDTH] = [line(1); 3];
    let y: [Pair;3] = [line(2),Pair { start: 7, end: 8 }, line(3)];
    let empty: [Pair;0] = [line(4); 0];
    x[1] = y[1];
    both(&y, &mut x);
    route(&mut x);
    print_uint(first(&x) as u64);
    print_uint(size(&y) as u64);
    print_uint(size(&empty) as u64);
}
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
must_trap() {
    link
    rc=0
    "$tmp/client" > "$tmp/out" 2> "$tmp/diag" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1 $rc"
    grep -q 'Makoto runtime check failed' "$tmp/diag" || fail "$1 $rc"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/client") || fail run
    [ "$out" = 1234730 ] || fail "output $out"
    sed 's/x\[1\] = y\[1\]/x[3] = y[1]/' "$tmp/main" | "$tool" > "$tmp/client.c" || fail bounds
    must_trap bounds
done
sed 's/out\[0\].start == out\[1\].start/out[0].start != out[1].start/' "$tmp/main" | "$checked" > "$tmp/client.c" || fail mutation
must_trap contract

n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject shared 's/let mut x:/let x:/'
reject shared-loan 's/fn route(out: \&mut /fn route(out: \&/'
reject alias 's/both(\&y,/both(\&x,/'
reject too-wide 's/WIDTH: usize = 3/WIDTH: usize = 1025/'
reject dynamic 's/fn route(out: \&mut \[Pair; WIDTH\])/fn route(out: \&mut [Pair])/'
reject subrange 's/route(\&mut x)/route(\&mut x[0..3])/'
reject zero-as-nonempty 's/first(\&x)/first(\&empty)/'
reject zero-as-slice 's/fn first(x: \&\[Pair;3\])/fn first(x: \&[Pair;0])/'
reject wrong-length 's/fn fill(out: \&mut \[Pair; 3\])/fn fill(out: \&mut [Pair; 4])/'
reject wrong-repeat 's/\[line(1); 3\]/[line(1); 2]/'
reject wrong-kind 's/\[line(1); 3\]/[1; 3]/'
reject short-list 's/, line(3)//'
reject short-list-empty 's/\[line(4); 0\]/[line(4)]/'
reject mixed-list 's/, line(3)/, 0/'
reject malformed-list 's/, line(3)/, , line(3)/'
reject loan-alias 's/let y: \[Pair;3\] = .*;/let y: \&[Pair;3] = \&x;/'
reject by-value 's/fn first(x: \&/fn first(x: /;s/first(\&x)/first(x)/'
reject owner 's/fn main()/struct Holder { data: Vec<u8> } fn bad(a: \&[Holder;2]) {} fn main()/'
reject borrowed-return 's/-> \[Pair;1\]/-> \&[Pair;1]/;s/; a }/; \&a }/'
reject nominal 's/fn first(x: \&\[Pair;3\])/#[derive(Copy)] struct Other { start: usize, end: usize } fn first(x: \&[Other;3])/;s/let head: Pair/let head: Other/'
cat > "$tmp/examples" <<'MKT'
mod items;
fn main() {}
#file items
pub fn first(data: &[Cell; 2]) -> Cell { data[0] }
pub fn replace(data: &mut [Cell; 1]) { data[0] = NEW; }
#spec items
#[derive(Copy)] pub struct Cell { pub n: u8 }
pub const NEW: Cell = Cell { n: 1 };
pub const OLD: Cell = Cell { n: 2 };
pub fn first(data: &[Cell; 2]) -> Cell
    ensures result == data[0];
pub fn replace(data: &mut [Cell; 1])
    ensures data[0] == NEW;
example first([OLD, NEW]) == OLD;
example first([NEW, OLD]) != OLD;
example replace([OLD] => [NEW]);
MKT
"$checked" < "$tmp/examples" > "$tmp/client.c" || fail examples
[ "$(grep -c '^m_bool admitted=' "$tmp/client.c")" = 3 ] || fail count
link -DMAKOTO_TEST
"$tmp/client" || fail proposals
cp "$tmp/examples" "$tmp/main"
reject mismatch 's/pub fn first(data: \&\[Cell; 2\]) -> Cell {/pub fn first(data: \&[Cell; 1]) -> Cell {/'
for mutation in 's/first(\[OLD, NEW\])/first([OLD])/' 's/\[OLD\] => \[NEW\]/[] => []/' 's/=> \[NEW\]/=> [NEW, NEW]/'; do
    sed "$mutation" "$tmp/examples" > "$tmp/bad"
    if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$mutation"; fi
    grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $mutation"
    n=$((n+1))
done
echo "Fixed record arrays passed both modes, three proposals, three traps and $n refusals."
