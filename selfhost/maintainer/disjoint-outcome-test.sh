#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-disjoint-outcome.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Disjoint outcome failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[linear]
struct Left { id: u64 }
#[linear]
struct Right { count: usize }
#[linear]
struct Holder { field: Option<Result<Left, Right>> }
#[derive(Copy)]
struct Error { status: i64 }
fn left(n: u64) -> Result<Left, Error> {
    if n == 0 { return Err(Error { status: -3 }); }
    Ok(Left { id: n })
}
fn right(n: usize) -> Result<Right, Error> {
    if n == 0 { return Err(Error { status: -4 }); }
    Ok(Right { count: n })
}
fn wrap_left(n: u64) -> Result<Holder, Error> {
    let source: Result<Left, Error> = left(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Ok(x)) }),
        Err(e) => Err(Error { status: e.status }),
    }
}
fn wrap_right(n: usize) -> Result<Holder, Error> {
    let source: Result<Right, Error> = right(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Err(x)) }),
        Err(e) => Err(Error { status: e.status }),
    }
}
fn empty() -> Result<Holder, Error> {
    Ok(Holder { field: None })
}
fn see_left(x: &Left) -> u64 { x.id }
fn see_right(x: &Right) -> u64 { x.count as u64 }
fn release_left(x: Left) -> u64 { let Left { id } = x; id }
fn release_right(x: Right) -> u64 { let Right { count } = x; count as u64 }
fn into(input: Holder) -> Result<Result<Left, Right>, i64>
    ensures match input.field {
        None => match result { Ok(_) => false, Err(c) => c == -9 },
        Some(_) => match result { Ok(_) => true, Err(_) => false },
    }
{
    let Holder { field } = input;
    match field {
        Some(r) => Ok(r),
        None => Err(-9),
    }
}
fn left_end(x: Left) uses io { let n: u64 = release_left(x); print_uint(n); }
fn right_end(x: Right) uses io { let n: u64 = release_right(x); print_uint(n); }
fn run() uses io {
    let outcome: Result<Holder, Error> = wrap_left(3);
    let device: Holder = match outcome {
        Ok(h) => h,
        Err(_) => { return; }
    };
    let handed: Result<Result<Left, Right>, i64> = into(device);
    match handed {
        Ok(raw) => match raw {
            Ok(a) => left_end(a),
            Err(b) => right_end(b),
        },
        Err(e) => print_int(e),
    }
}
fn main() uses io { run(); }
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
sed 's/wrap_left(3)/wrap_right(7)/' "$tmp/main" > "$tmp/right"
sed 's/wrap_left(3)/empty()/' "$tmp/main" > "$tmp/empty"
sed 's/wrap_left(3)/wrap_left(0)/' "$tmp/main" > "$tmp/failed"
for tool in "$regular" "$checked"; do
    for path in main right empty failed; do
        expected=3
        if [ "$path" = right ]; then expected=7; fi
        if [ "$path" = empty ]; then expected=-9; fi
        if [ "$path" = failed ]; then expected=; fi
        "$tool" < "$tmp/$path" > "$tmp/client.c" || fail "compile $path"
        link
        [ "$("$tmp/client")" = "$expected" ] || fail "execution $path"
    done
done
sed 's/Err(c) => c == -9/Err(c) => c == -5/' "$tmp/empty" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
# Exercise the same transfer through an impl and a separate specification.
{
    echo 'mod channel;'
    echo 'fn main() uses io { channel::run(); }'
    echo '#file channel'
    sed -e '/^struct Holder /d' -e '/^#\[linear\]$/d' \
        -e 's/^struct Left /#[linear] struct Left /' \
        -e 's/^struct Right /#[linear] struct Right /' \
        -e 's/^fn into(input: Holder)/impl Holder { pub fn into(self)/' \
        -e '/^    ensures match input.field/,/^    }$/d' \
        -e 's/ = input;/ = self;/' -e 's/^fn left_end/} fn left_end/' \
        -e 's/^fn run/pub fn run/' -e 's/into(device)/device.into()/' \
        -e '/^fn main()/d' "$tmp/main"
    cat <<'MKT'
#spec channel
#[linear]
pub struct Holder { field: Option<Result<Left, Right>> }
impl Holder {
    pub fn into(self) -> Result<Result<Left, Right>, i64>
        ensures match self.field {
            None => match result { Ok(_) => false, Err(c) => c == -9 },
            Some(_) => match result { Ok(_) => true, Err(_) => false },
        };
}
pub fn run() uses io;
example Holder::into(Holder { field: None }) == Err(-9);
example Holder::into(Holder { field: None }) != Err(-2);
MKT
} > "$tmp/method"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/method" > "$tmp/client.c" || fail method
    link
    [ "$("$tmp/client")" = 3 ] || fail "method call"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 2 ] || fail "example inventory"
link -DMAKOTO_TEST
"$tmp/client" || fail examples
sed 's/!= Err(-2)/!= Err(-9)/' "$tmp/method" > "$tmp/false-example"
"$checked" < "$tmp/false-example" > "$tmp/client.c" || fail "changed example"
link -DMAKOTO_TEST
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed changed example"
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
reject wrong-error 's/Result<Left, Right>, i64/Result<Left, Right>, u64/g'
reject wrong-outer 's/Result<Left, Right>, i64/Result<Right, Left>, i64/g'
reject same-inner 's/Result<Left, Right>, i64/Result<Left, Left>, i64/g'
reject unknown 's/Result<Left, Right>, i64/Result<Left, Unknown>, i64/g'
reject truncated 's/Result<Left, Right>, i64/Result<Left, Right, i64/g'
reject extra 's/Result<Left, Right>, i64/Result<Left, Right>, i64, u8/g'
reject extra-arg 's/fn into(input: Holder)/fn into(input: Holder, extra: u8)/;s/into(device)/into(device, 0)/'
reject shared 's/input: Holder/input: \&Holder/;s/into(device)/into(\&device)/'
reject bad-tag 's/Some(r) => Ok(r)/Some(r) => Err(-4)/'
reject wildcard 's/Some(r) => Ok(r)/Some(_) => Err(-4)/'
reject dropped 's/Some(r) => Ok(r)/Some(r) => Ok(input)/'
reject illegal-empty 's/None => Err(-9)/None => Ok(input)/'
reject ignored 's/let handed: Result<Result<Left, Right>, i64>/let _/; /    match handed {/,/^    }/d'
reject inferred 's/let handed: Result<Result<Left, Right>, i64>/let handed/'
reject mutable 's/let handed:/let mut handed:/'
reject wrong-local 's/handed: Result<Result<Left, Right>/handed: Result<Result<Right, Left>/'
reject delayed 's/match handed/print_uint(0); match handed/'
reject repeated 's/match handed/match handed { Ok(_) => print_uint(0), Err(_) => print_uint(0), } match handed/'
reject alias 's/match handed/let other = handed; match handed/'
reject prior 's/match handed/let other = into(device); match handed/'
reject late 's/Err(e) => print_int(e)/Err(e) => { let bad = into(device); print_int(e); }/'
reject repeat-result 's/Err(e) => print_int(e)/Err(e) => { let bad = handed; print_int(e); }/'
reject wildcard-result 's/Ok(raw) => match raw/Ok(_) => match raw/'
reject wrong-result 's/Ok(raw) => match raw/Ok(raw) => match handed/'
reject wrong-branch 's/Ok(raw) => match raw/Err(raw) => match raw/'
reject missing-result '/Ok(raw) => match raw/,/^        },/d'
reject ignore-left 's/Ok(a) => left_end(a)/Ok(_) => print_uint(0)/'
reject ignore-right 's/Err(b) => right_end(b)/Err(b) => print_uint(0)/'
reject swapped 's/Ok(a) => left_end(a)/Ok(a) => right_end(a)/'
reject duplicate-arm 's/Err(b) => right_end(b)/Ok(b) => left_end(b)/'
reject reused 's/Ok(a) => left_end(a)/Ok(a) => { left_end(a); left_end(a); }/'
reject non-owner 's/Ok(a) => left_end(a)/Ok(a) => see_left(\&a)/'
echo "Disjoint outcomes passed both modes, four paths, two proposals, two checked traps and $n refusals."
