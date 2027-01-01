#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE [ENGINE]]
# Follow the original words around the grouped batch and compare every
# answer with the Python program. The images hold no batch and are never
# executed. SYMBOLIC_CIRCUIT names a built circuit program. ENGINE is the
# output of ../pcode_effects/engine.sh. With it, the recorded p-code is
# translated again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE [ENGINE]]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/../$1" "$tmp/$1.bin" >&2 || return 1
    echo "$tmp/$1.bin"
}
if [ "$#" = 1 ]; then bin=$(tool linked_caller); else bin=$2; fi
engine=
if [ "$#" = 3 ]; then engine=$(CDPATH='' cd -- "$3" && pwd); fi
circuits=${SYMBOLIC_CIRCUIT:-$(tool symbolic_circuit)}
. "$here/../isa_checks/observe.sh"
checks=$here/../vector_checks/fixtures
for name in caller caller-isa.json; do gzip -dc "$checks/$name.gz" >"$tmp/$name"; done
for name in link pcode; do gzip -dc "$here/fixtures/$name.gz" >"$tmp/$name"; done
cp "$here"/fixtures/*.json "$tmp"
cp "$here/../runtime_observer/fixtures/steps.json" "$tmp"
cp "$here/../runtime_observer/fixtures/plan.json" "$tmp/counter.json"
cd "$tmp"
echo '{"loads":8,"stores":53,"stack_bytes":608,"initialized_bytes":418}' >expected.json
session() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" "$@"; }

# The assertion and the counter, with one changed bit at a time.
jq -c '[.steps[][:3]]' edits.json >edits
session follow answers caller steps.json expected.json counter.json edits
jq -c '.[]' answers >left
jq -c '.steps[][3]' edits.json | cmp left -

# The closure, the adapter and the thunk.
session callers driver caller
jq -c .accesses driver >left
jq -c . "$checks/accesses.json" | cmp left -
jq -c '[.words,.guard_paths,.failure_edges,.success,(.calls | length),.calls[-1]]' driver >left
jq -c .callers edits.json | cmp left -
# patched POSITION MASK ; change one word of the image.
patched() {
    word=$(od -An -tu4 -j"$1" -N4 caller | tr -d ' ')
    word=$(jq -n --argjson a "$word" --argjson m "$2" 'def bit(n): (. / n | floor) % 2;
        if ($a | bit($m)) == 1 then $a - $m else $a + $m end')
    cp caller changed
    printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $((word%256)) $((word/256%256)) $((word/65536%256)) $((word/16777216)))" |
        dd of=changed bs=1 seek="$1" conv=notrunc 2>/dev/null
}
jq -r '.words[] | "\(.[0]) \(.[1])"' edits.json >words
while read -r pc mask; do
    patched "$pc" "$mask"
    rm -f report
    session callers report changed
    if jq -e 'type == "object"' report >/dev/null; then echo null; else jq -c . report; fi
done <words >left
jq -c '.words[][2]' edits.json | cmp left -

# Thirteen objects in one address space.
"$bin" layout 1456 816 >layout
test "$("$z3" -in <layout | tr '\n' ' ')" = 'sat unsat '
grep -v 'origin_capture 8) origin_stack)' layout >open
test "$("$z3" -in <open | tr '\n' ' ')" = 'sat sat '
"$bin" layout 1457 816 >odd
test "$("$z3" -in <odd | tr '\n' ' ')" = 'sat sat '

# Strings, vtables, locations and fixups that moved with the link.
test "$("$bin" constants link index.json)" = ok
jq -c '.[]' changes.json >changes
while read -r row; do
    cp link moved
    cp index.json index
    case $row in
        '["'*) jq -c "$(printf '%s\n' "$row" | jq -r '.[0]')" index.json >index ;;
        *) at=$(printf '%s\n' "$row" | jq '.[0]')
            byte=$(od -An -tu1 -j"$at" -N1 link | tr -d ' ')
            printf "$(printf '\\%03o' $((byte%2 == 0 ? byte+1 : byte-1)))" |
                dd of=moved bs=1 seek="$at" conv=notrunc 2>/dev/null ;;
    esac
    code=0
    "$bin" constants moved index >out 2>why || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat why)" = "$(printf '%s\n' "$row" | jq -r '.[1]')"
done <changes

# The same 479 words through SLEIGH and as 17 formulas.
"$bin" fetches caller plan.json | jq -c . >left
jq -c .fetches caller-isa.json | cmp left -
"$bin" words caller plan.json >asked
if [ -n "$engine" ]; then
    sleigh asked found
    cmp pcode found
fi
test "$(wc -l <asked)" -eq "$(wc -l <pcode)"
session effects formulas caller plan.json pcode
sed -n 1p formulas >left
jq -c .costs caller-isa.json | cmp left -
i=0
while [ "$i" -lt 17 ]; do
    label=$(jq -r ".jobs[$i][0]" plan.json)
    sed -n "$((i+2))p" formulas >graph
    "$circuits" expression sleigh graph >problem
    test "$(digest problem)" = "$(jq -r --arg label "$label" '.certificates[$label][0]' caller-isa.json)"
    i=$((i+1))
done
# One changed address, a missing row and a wrong kind of input.
sed '80s/\["const",160,8\]/["const",168,8]/' pcode >wrong
rm -f report
session effects report caller plan.json wrong
test "$(cat report)" = '"different effects at 0x10000308c"'
refuse() {
    code=0
    session "$@" 2>why || code=$?
    test "$code" = 1
    test ! -e refused
}
sed '$d' pcode >few
refuse effects refused caller plan.json few
refuse follow refused caller plan.json expected.json counter.json edits
head -c 60000 caller >short
refuse callers refused short
echo 'linked caller: ok'

# Without --isa the kind of the link has to be named, and no other option
# fits the controls.
misused() {
    for shell in sh bash; do
        command -v "$shell" >/dev/null || continue
        code=0
        env Z3="$z3" "$shell" "$here/../vector_caller.sh" "$@" >partial 2>why || code=$?
        test "$code" = 2
        test ! -s partial
        grep -q '^usage: vector_caller.sh' why
    done
}
misused --image caller
misused --image caller --mutations
misused --isa --image caller --engine engine --sail caller
misused --controls --kind chain --engine engine

# vector_caller.sh must not use another SLEIGH model or an engine without a record.
mkdir engine
printf 'another model' >engine/AARCH64.sla
printf '#!/bin/sh\n: >"%s/used"\n' "$tmp" >engine/translate
chmod +x engine/translate
unused() {
    for shell in sh bash; do
        command -v "$shell" >/dev/null || continue
        code=0
        env Z3="$z3" LINKED_CALLER="$bin" VECTOR_CHECKS=echo RELOCATION=echo HANDLER_CHECKS=echo TIMED_CLOSURE=echo \
            "$shell" "$here/../vector_caller.sh" --controls --engine engine >partial 2>why || code=$?
        test "$code" = 1
        test ! -s partial
        grep -Fxq "$1" why
        test ! -e used
    done
}
unused 'no record of the SLEIGH engine'
printf '{"pypcode":"4.1.0","pspec":"%s","translate":"%s"}\n' \
    45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9 "$(digest engine/translate)" >engine/engine.json
unused 'different SLEIGH model'
finished=yes
