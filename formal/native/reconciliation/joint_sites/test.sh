#!/bin/sh
# Compare the site checks with the results of the Python host. model.c has
# the shift callers of a translated Arm model, each cut to the statements
# around the shift. Every line of fixtures/cases has a mode, a file, an
# edit of that file and the reason the Python host gave.
# usage: test.sh [BINARY]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/joint_sites.XXXXXX")
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/joint_sites
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
mkdir "$tmp/data"
cp "$here"/fixtures/* "$tmp/data/"
cd "$tmp/data"

accepted=0
refused=0
expect() {
    want=$1
    shift
    "$bin" "$@" >out
    cmp out "$want" || { echo "Different reply for $*" >&2; exit 1; }
    accepted=$((accepted+1))
}
# refuse REASON ARGUMENT...
refuse() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    [ "$(cat err)" = "$reason" ] || { cat err >&2; echo "Expected $reason" >&2; exit 1; }
    refused=$((refused+1))
}
# checked COMMAND... runs one of the two source checks on the current files.
checked() {
    mode=$1
    shift
    if [ "$mode" = arithmetic ]; then "$@" arithmetic runtime.c model.c spans.json
    else "$@" stubs bodies.json base.sail first.sail second.sail; fi
}

echo ok >ok
checked arithmetic expect shifts.json
checked stubs expect ok
while IFS='|' read -r mode name edit reason; do
    cp "$here/fixtures/$name" saved
    sed "$edit" saved >"$name"
    if cmp -s saved "$name"; then echo "Unchanged $edit" >&2; exit 1; fi
    checked "$mode" refuse "$reason"
    mv saved "$name"
done <cases

# Two models may differ in one definition only.
printf 'head\nint f() { return 1; }\ntail\n' >one.c
printf 'head\nint f() { return 12; }\ntail\n' >two.c
echo '{"f":[5,26],"g":[0,4]}' >one.json
echo '{"f":[5,27],"g":[0,4]}' >two.json
expect ok outside f one.c one.json two.c two.json
refuse 'unrelated policy change' outside g one.c one.json two.c two.json
sed 's/tail/tale/' two.c >three.c
refuse 'unrelated policy change' outside f one.c one.json three.c two.json
sed 's/head/heap/' two.c >three.c
refuse 'unrelated policy change' outside f one.c one.json three.c two.json
refuse 'invalid joint sites' outside h one.c one.json two.c two.json
echo '{"f":[5,99],"g":[0,4]}' >three.json
refuse 'invalid joint sites' outside f one.c one.json two.c three.json

# A refused comparison names the trial.
sed -n 1p refusals >first
sed -n 2p refusals >second
expect first refusal trials.json state 0 'record 3 byte 40'
expect second refusal trials.json access 1 'record 0 byte 1'
refuse 'invalid joint sites' refusal trials.json access 2 'record 0 byte 1'

# Each reply has its length in front, in trial order.
mkdir replies
printf ab >replies/00000.clean
: >replies/00000.events
printf c >replies/00001.clean
printf defg >replies/00001.events
printf '\002\0\0\0\0\0\0\0ab\0\0\0\0\0\0\0\0\001\0\0\0\0\0\0\0c\004\0\0\0\0\0\0\0defg' >framed
expect framed frames replies 2 clean events
refuse 'invalid joint sites' frames replies 3 clean events

finished=yes
echo "Matched $accepted replies and refused $refused changed inputs."
