#!/bin/sh
# Check the linked bodies separately from the companion's closed proposals.
set -eu
if [ "$#" -ne 3 ] || [ ! -x "$1" ] || [ ! -x "$2" ] || [ ! -x "$3" ]; then
    echo "usage: $0 LAYOUT SEED CHECKED" >&2
    exit 2
fi
layout=$1 seed=$2 checked=$3
root=$(CDPATH='' cd "$(dirname "$0")/../../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-links.XXXXXXXX")
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'History link check failed (%s)\n' "$1" >&2; exit 1; }
mkdir "$tmp/src" "$tmp/linked"
cp "$root/examples/learn-recursive/src/history.mkt" "$root/examples/learn-recursive/src/history.spec.mkt" "$tmp/src/"
printf 'mod history;\nfn main() {}\n' > "$tmp/src/main.mkt"
sh "$root/toolchain/input.sh" "$tmp/src" history > "$tmp/source"

# Use the entire public representation. Only the first two readings
# contribute to the result, even when later nodes have different values.
cat > "$tmp/linked/main.mkt" <<'MKT'
mod history;
fn single(value: u8, expected: u16) {
    let n = history::Node { value: value, tail: None };
    assert history::score(&n) == expected;
    assert history::preview(&n) == expected;
}
fn chain(current: u8, prior: u8, last: u8, expected: u16) {
    let a = history::MakotoLink7 { value: last };
    let b = history::MakotoLink6 { value: 12, tail: Some(a) };
    let c = history::MakotoLink5 { value: 11, tail: Some(b) };
    let d = history::MakotoLink4 { value: 10, tail: Some(c) };
    let e = history::MakotoLink3 { value: 9, tail: Some(d) };
    let f = history::MakotoLink2 { value: 8, tail: Some(e) };
    let g = history::MakotoLink1 { value: prior, tail: Some(f) };
    let n = history::Node { value: current, tail: Some(g) };
    assert history::score(&n) == expected;
    assert history::preview(&n) == expected;
}
fn main() {
    single(0, 0);
    single(7, 14);
    single(255, 510);
    chain(1, 7, 0, 9);
    chain(6, 7, 13, 19);
    chain(6, 7, 255, 19);
    chain(7, 0, 1, 14);
    chain(255, 255, 0, 765);
}
MKT
link_history() {
    "$layout" --link-body < "$1" > "$tmp/linked/history.mkt"
    "$layout" --link-spec < "$1" > "$tmp/linked/history.spec.mkt"
    sh "$root/toolchain/input.sh" "$tmp/linked" history > "$2"
}
build() {
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
}
examples() {
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = 5 ] || fail 'expected five history examples'
    build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
}
trap_case() {
    status=0
    "$tmp/program" > "$tmp/log" 2>&1 || status=$?
    [ "$status" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail "$1"
}
link_history "$tmp/source" "$tmp/program.mkt"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/program.mkt" > "$tmp/program.c"
    build
    "$tmp/program"
done
examples
"$tmp/program"

# Token boundaries, comments and spaced generic closers carry no meaning.
sed 's/Box<Node>>/Box < Node > >/g;s/(\*node).value/( * node ).value/g;s/let extra/let extra \/\/ ignored MakotoLink1, (*node).value and #spec history\
/' "$tmp/source" > "$tmp/spaced"
link_history "$tmp/spaced" "$tmp/spaced.mkt"
"$checked" < "$tmp/spaced.mkt" > "$tmp/program.c"
build
"$tmp/program"

# The body must still use the arithmetic in the original module.
sed 's/) \* 2 + extra/) * 3 + extra/' "$tmp/source" > "$tmp/triple"
link_history "$tmp/triple" "$tmp/triple.mkt"
"$checked" < "$tmp/triple.mkt" > "$tmp/program.c"
build
trap_case 'changed input arithmetic'

# Change only the compiled companion. A wrong proposal must fail in
# example mode and a wrong postcondition must fail on a real call.
for edit in 's/admits[[:space:]]*14[[:space:]]*;/admits 13;/' 's/forbids[[:space:]]*2[[:space:]]*;/forbids 9;/' '/^#spec history$/,$s/==/!=/'; do
    sed "$edit" "$tmp/program.mkt" > "$tmp/changed.mkt"
    if cmp -s "$tmp/changed.mkt" "$tmp/program.mkt"; then fail "missing mutation $edit"; fi
    "$checked" < "$tmp/changed.mkt" > "$tmp/program.c"
    case "$edit" in
        *'#spec'*) build ;;
        *) examples ;;
    esac
    trap_case "$edit"
done

# Extend the original four-node proposal. Verify that the last link
# survives lowering, since the score alone cannot detect truncation.
sed 's/Node { value: 9, tail: None }/Node { value: 9, tail: Some(Node { value: 10, tail: Some(Node { value: 11, tail: Some(Node { value: 12, tail: Some(Node { value: 13, tail: None }) }) }) }) }/' \
    "$tmp/source" > "$tmp/eight"
link_history "$tmp/eight" "$tmp/full.mkt"
tr -d '[:space:]' < "$tmp/linked/history.spec.mkt" > "$tmp/compact"
grep -Fq 'MakotoLink7{value:13' "$tmp/compact" || fail 'lost eighth reading'
"$checked" < "$tmp/full.mkt" > "$tmp/program.c"
examples
"$tmp/program"

# Preserve every token of a typed constant in a closed proposal.
sed 's/value: 13,/value: u8::MAX,/' "$tmp/eight" > "$tmp/constant"
link_history "$tmp/constant" "$tmp/constant.mkt"
grep -Fq 'u8::MAX' "$tmp/linked/history.spec.mkt" || fail 'lost typed constant'
"$checked" < "$tmp/constant.mkt" > "$tmp/program.c"
examples
"$tmp/program"

refuse() {
    sed "$2" "$1" > "$tmp/invalid"
    if cmp -s "$1" "$tmp/invalid"; then fail "missing mutation $2"; fi
    for mode in --link-body --link-spec; do
        status=0
        "$layout" "$mode" < "$tmp/invalid" > "$tmp/out" 2> "$tmp/log" || status=$?
        if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then fail "$mode $2 ($status)"; fi
    done
}
refuse "$tmp/eight" 's/Node { value: 13, tail: None }/Node { value: 13, tail: Some(Node { value: 14, tail: None }) }/'
while IFS= read -r edit; do
    refuse "$tmp/source" "$edit"
done <<'CHANGES'
s/Box<Node>/Box<Other>/g
s/value: 7, tail: None/value: 256, tail: None/
s/value: 7, tail: None/value: 7u16, tail: None/
s/Option<Box<Node>>/Option<Node>/g
s/pub tail: Option<Box<Node>>/pub tail: Node/
s/n: &Node/n: \&mut Node/g
s/Some(node) => (\*node).value/Some(n) => (*n).value/
s/(\*node).value as u16/node/
s/None => 0u16/None => score(\&n)/
s/pub struct Node {/pub struct MakotoLink1 { pub value: u8 } pub struct Node {/
CHANGES
echo 'Linked history bodies, five examples, contract controls and the eight-node limit passed.'
