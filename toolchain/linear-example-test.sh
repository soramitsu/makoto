#!/bin/sh
# Nested linear option tests inspect only the result tag.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-tags.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Linear example failed ($1)" >&2; exit 1; }
cat > "$tmp/tags" <<'MKT'
mod fixture;
fn main() {}
#file fixture
pub fn open(x: Option<Left>) -> Option<Holder> {
    match x {
        Some(t) => Some(Holder { field: Some(Ok(t)) }),
        None => None,
    }
}
pub fn is_open(value: &Holder) -> bool {
    match value.field {
        Some(_) => true,
        None => false,
    }
}
#spec fixture
#[linear]
pub struct Left { id: u64 }
#[linear]
pub struct Right { n: usize }
#[linear]
pub struct Holder { field: Option<Result<Left, Right>> }
pub fn open(x: Option<Left>) -> Option<Holder>
    ensures match x {
        None => match result { Some(_) => false, None => true },
        Some(_) => match result { Some(_) => true, None => false },
    };
pub fn is_open(value: &Holder) -> bool
    ensures match value.field { None => !result, Some(_) => true };
example open(None) == None;
example open(None) != Some(Holder { field: None });
example is_open(Holder { field: None }) == false;
example is_open(Holder { field: None }) != true;
MKT
# Include the live move and consumption test, then use only closed
# constructors as hypothetical arguments to its public take function.
base=$(dirname "$0")/maintainer/linear-payload-test.sh
sed -n '/^mod packets;$/,/^MKT$/{/^MKT$/!p;}' "$base" > "$tmp/messages"
cat >> "$tmp/messages" <<'MKT'
example take(Message { data: packets::Data { bytes: [65, 66], ends: [2], count: 2 } }) == 2;
example take(Message { data: packets::Data { bytes: [65, 66], ends: [2], count: 2 } }) != 3;
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    for test in tags messages; do
        output=
        count=4
        if [ "$test" = messages ]; then output=44033; count=2; fi
        "$tool" < "$tmp/$test" > "$tmp/client.c" || fail "compile $test"
        link
        [ "$("$tmp/client")" = "$output" ] || fail "client $test"
        if [ "$tool" = "$checked" ]; then
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq "$count" ] || fail "coverage $test"
            link -DMAKOTO_TEST
            "$tmp/client" || fail "examples $test"
        fi
    done
done
trap_case() {
    sed "$2" "$tmp/$1" > "$tmp/trap"
    if cmp -s "$tmp/$1" "$tmp/trap"; then fail "unchanged $2"; fi
    "$checked" < "$tmp/trap" > "$tmp/client.c" || fail "compile $2"
    link -DMAKOTO_TEST
    rc=0
    "$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
    [ "$rc" -eq 101 ] || fail "missed $2 (exit $rc)"
}
trap_case tags 's/example open(None) == None;/example open(None) != None;/'
trap_case tags 's/example open(None) != Some/example open(None) == Some/'
trap_case messages 's/count: 2 } }) == 2/count: 2 } }) == 3/'
trap_case messages 's/count: 2 } }) != 3/count: 2 } }) != 2/'
n=0
reject() {
    sed "$2" "$tmp/${3:-tags}" > "$tmp/bad"
    if cmp -s "$tmp/${3:-tags}" "$tmp/bad"; then fail "unchanged $1"; fi
    if "$checked" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
    grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    n=$((n+1))
}
reject capture 's/Some(_) => false/Some(t) => false/'
reject missing 's/Some(_) => false, None => true/Some(_) => false/'
reject duplicate 's/Some(_) => false/None => false/'
reject precondition 's/ensures match x/requires match x/'
reject wrong-output 's/Some(Holder { field: None })/Some(Left { id: 1 })/'
reject wrong-field 's/Some(Holder { field: None })/Some(Holder { id: 1 })/'
reject malformed 's/example open(None)/example open(None(3))/'
reject free 's/example open(None)/example open(x)/'
reject donor 's/Message { data: packets::Data { bytes: \[65, 66\], ends: \[2\], count: 2 } }/Message { data: msg.data }/' messages
reject foreign 's/packets::Data { bytes: \[65, 66\]/pending::Data { bytes: [65, 66]/' messages
reject invalid-byte 's/bytes: \[65, 66\]/bytes: [65, 256]/' messages
reject invalid-count 's/count: 2 } })/count: false } })/' messages
echo "Linear records passed six checked examples, four traps and $n refusals."
