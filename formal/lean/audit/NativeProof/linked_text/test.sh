#!/usr/bin/env bash
# The text binder against a changed library and a changed observation. The
# front end accepts the four changed sources, so the reviewed declarations or
# the reviewed inventory must refuse them. ../linked_controls/check.sh has the
# edits of the proof templates. Lean is not needed.
set -euo pipefail
if [[ $# != 0 ]]; then echo "usage: $0" >&2; exit 2; fi
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/linked-text-test.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/linked_text/library.sh"
if [[ -z ${LINKED_TEXT:-} ]]; then
    build_library_tool linked_text
    LINKED_TEXT=$work/linked_text/target/debug/linked_text
fi
library_observer
export LC_ALL=C
prelude=$root/formal/lean/Makoto/Prelude.lean
library=$root/std/text

check() { "$LINKED_TEXT" makoto_text module "$1" "$prelude" "$here"; }
observe() {
    "$MAKOTOC" emit-core --std "$work/library-std" "$1" > "$2/core"
    "$LINKED_STORE" package "$2/core" "$2"
}
# The binder must print no module and end with the code of its only message.
reject() {
    local name=$1 code=$2 reason=$3 status=0
    check "$work/$name" > "$work/module" 2> "$work/message" || status=$?
    printf '%s\n' "$reason" > "$work/reason"
    if [[ $status != "$code" || -s $work/module ]] || ! cmp -s "$work/message" "$work/reason"; then
        echo "expected the refusal of $name with $code ($reason), got $status" >&2
        cat "$work/message" >&2
        exit 1
    fi
    echo "Refused $name: $reason."
}
# One line of a copy of the library is changed.
source_edit() {
    local name=$1 file=$2 edit=$3
    mkdir "$work/$name"
    cp -R "$library" "$work/$name/source"
    sed "$edit" "$library/src/$file" > "$work/$name/source/src/$file"
    if [[ $(diff "$library/src/$file" "$work/$name/source/src/$file" | grep -c '^>') != 1 ]]; then
        echo "the edit $name must change one line of $file" >&2
        exit 1
    fi
    observe "$work/$name/source" "$work/$name"
}
# The observation is copied and the named files pass through an awk program.
# Its statements end in a zero byte and may have several lines.
output_edit() {
    local name=$1 edit=$2 file
    shift 2
    cp -R "$work/original" "$work/$name"
    for file; do
        if [[ $file == statements ]]; then
            tr '\000\n' '\n\000' < "$work/original/$file" | tr '\000' '\001' | awk "$edit" |
                tr '\001' '\000' | tr '\000\n' '\n\000' > "$work/$name/$file"
        else
            awk "$edit" "$work/original/$file" > "$work/$name/$file"
        fi
        if cmp -s "$work/original/$file" "$work/$name/$file"; then
            echo "the edit $name must change $file" >&2
            exit 1
        fi
    done
}

declarations='review the changed package declarations'
inventory='review the changed text inventory'
mkdir "$work/original"
observe "$library" "$work/original"
check "$work/original" > "$work/expected"
test -s "$work/expected"

source_edit surrogate string.spec.mkt 's/s\[i\] == 237 && s\[i + 1\] >= 160/s[i] == 237 \&\& s[i + 1] >= 161/'
reject surrogate 2 "$declarations"
source_edit bound string.spec.mkt 's/requires i < bytes(self)\.len()/requires i <= bytes(self).len()/'
reject bound 3 "$inventory"
source_edit length string.mkt '/pub fn byte_len(/{n;s/self\.storage\.len()/0/;}'
reject length 3 "$inventory"
source_edit lemma string.mkt 's/append_text(bytes(self), text@);//'
reject lemma 3 "$inventory"

output_edit definition '!done && sub(/191/, "192") { done = 1 } { print }' Defs.lean
reject definition 2 "$declarations"
output_edit statement '!done && sub(/<=|≤/, "<") { done = 1 } { print }' statements
reject statement 5 'incorrect goal digest'
output_edit digest 'NR == 1 { sub(/.$/, /0$/ ? "1" : "0") } { print }' inventory.tsv
reject digest 3 "$inventory"
output_edit missing 'NR > 1 { print last } { last = $0 }' inventory.tsv statements
reject missing 3 "$inventory"
output_edit repeated '{ print; last = $0 } END { print last }' inventory.tsv statements
reject repeated 3 "$inventory"

check "$work/original" > "$work/repeated-module"
cmp "$work/expected" "$work/repeated-module"
echo 'Refused four changed libraries and five changed observations for their stated reasons. The unchanged library was accepted before and after them.'
