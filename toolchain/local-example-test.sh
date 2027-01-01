#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-example.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Local examples check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod packets;
mod other;
fn main() {}
#file packets
fn fill(src: &[u8; 2], dst: &mut [u8; 2]) -> bool
    ensures dst == src
    ensures result == (src[0] != 0)
{
    dst[0] = src[0];
    dst[1] = src[1];
    src[0] != 0
}
example fill([0u8; 2], [9u8; 2] => [0u8; 2]) == false;
example fill([0u8; 2], [9u8; 2] => [9u8; 2]) != false;
example fill([3u8; 2], [0u8; 2] => [3u8; 2]) == true;
fn length(text: &[u8]) -> usize
    ensures result == text.len()
{
    text.len()
}
example length("abc") == 3;
example length("") != 1;
#file other
fn different(x: u64) -> u64 ensures result == x { x }
example different(42) == 42;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 6 ] || fail 'proposal count'
    "$work/test"
done
trap_bad 's/== true;/== false;/'
trap_bad 's/!= false;/== false;/'
trap_bad 's/"abc") == 3/"abc") == 2/'
trap_bad 's/42) == 42/42) != 42/'
reject 's/length("abc")/different(3)/'
reject 's/length("abc")/other::different(3)/'
reject 's/length("abc")/unknown("abc")/'
reject 's/example length("abc")/example length(text)/'
reject 's/example length("")/example length(1)/'
reject 's/length("") != 1;/length("") != 1/'
reject 's/length("") != 1;/length("") != 1u8;/'
reject 's/example fill(\[3u8; 2\]/example fill([3u8; 3]/'
reject 's/\[9u8; 2\] =>/\[9u8; 3\] =>/'
reject 's/=> \[3u8; 2\]/=> [3u8; 1]/'
reject 's/=> \[3u8; 2\]/=> [false; 2]/'
reject 's/=> \[3u8; 2\]/=> [256; 2]/'
reject 's/=> \[3u8; 2\]/=> src/'
reject 's/== false;/== 0;/'
reject 's/length(text: \&\[u8\])/length(text: \&mut [u8])/'
reject 's/ensures result == text.len()//'

# A root can have its own examples before and after main. A module of
# the same program may define an unrelated item with the same name.
cat > "$work/main.mkt" <<'MKT'
mod other;
fn controls() -> bool { true }
example controls() admits true;
fn read(x: usize) -> usize ensures result == x { x }
example read(19) admits 19;
fn main() {}
example read(20) forbids 21;
#file other
fn read(x: usize) -> usize ensures result == 0 { 0 }
example read(19) admits 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 4 ] || fail 'root proposal count'
    "$work/test"
done
trap_bad 's/read(19) admits 19/read(19) forbids 19/'
trap_bad 's/read(20) forbids 21/read(20) admits 21/'
reject 's/controls() admits true/controls() admits 1/'
reject 's/controls() admits true/controls(1) admits true/'
reject 's/controls() admits true/controls() forbids true/'
reject 's/example controls()/example unknown()/'
reject 's/example controls()/example read(1)/'
reject 's/example read(19) admits 19;/example read(x) admits 19;/'
reject 's/example read(19) admits 19;/example read(19) admits 19/'

sed -e '/^mod /d' -e '/^#file/,$d' "$work/main.mkt" > "$work/standalone.mkt"
for tool in "$seed" "$checked"; do
    build "$tool" "$work/standalone.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 3 ] || fail 'single-file count'
    "$work/test"
done
echo 'Local module and root examples passed proposal counts, inverted proposals and refusals.'
