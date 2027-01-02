#!/bin/sh
# Check the package interpreter and the metered compiler on the same sources.
# The test front end emits Core even for examples with open proof obligations.
# The installed command must refuse those packages (evaluate_command/linked-check.sh).
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
MAKOTO_TOOLS=$(CDPATH='' cd "${1:-$root/target/toolchain}" && pwd -P)
export MAKOTO_TOOLS LC_ALL=C
seed=$MAKOTO_TOOLS/makoto-seed
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-contracts.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${EVALUATE_PARTS:-}" ]; then
    EVALUATE_PARTS=$tmp/parts
    sh "$here/../build.sh" "$seed" "$EVALUATE_PARTS"
else
    EVALUATE_PARTS=$(CDPATH='' cd "$EVALUATE_PARTS" && pwd -P)
fi
cd "$root"
export EVALUATE_PARTS
export OPTIMIZE=${OPTIMIZE:--O0}
KEEP="$tmp/front" sh toolchain/front/check.sh "$seed" makotoc
mkdir "$tmp/std"
cp std/*.mkt std/text/src/*.mkt std/collections/src/*.mkt std/uint/src/*.mkt std/bigint/src/*.mkt "$tmp/std/"
modules() {
    prefix=$1
    shift
    for name do inputs="$inputs $prefix$name"; done
}
inputs="toolchain/base/diag toolchain/learn/big/domain"
modules toolchain/certify/cert_ text value number json digest
modules toolchain/core/ wire declarations execution specs
modules toolchain/image/ image core_ids core_types
modules toolchain/validate/val_ print diag types spec flow profile body records graph items
modules toolchain/interp/int_ big heap types code eval sched body world state builtin exec run admit
modules toolchain/learn/evaluate_command/leval_ types json cells file rows pure layout execute
# Module paths are relative to the repository root and contain no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$seed" "$here/observe.mkt" "$tmp/observe" --host \
    --std "binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_value json_object json_text json_string little_endian path sha256 unicode utf8" -- $inputs

fixture() {
    pkg=$here/$1
    "$tmp/front/makotoc" emit-core --std "$tmp/std" "$pkg" > "$tmp/core"
}
# Run both commands before comparing their exit codes and their complete
# streams. No previous row or second error may leak on failure.
run() {
    name=$1
    printf '[%s]\n' "$2" > "$tmp/rows"
    core=0
    "$tmp/observe" "$tmp/core" "$name" "$tmp/rows" > "$tmp/c.out" 2> "$tmp/c.err" || core=$?
    meter=0
    sh "$here/../evaluate.sh" "$pkg" --item "$name" --inputs "$tmp/rows" > "$tmp/m.out" 2> "$tmp/m.err" || meter=$?
}
check() {
    test "$core" = "$1" && test "$meter" = "$2" &&
        diff -u "$tmp/c.stdout" "$tmp/c.out" && diff -u "$tmp/c.stderr" "$tmp/c.err" &&
        diff -u "$tmp/m.stdout" "$tmp/m.out" && diff -u "$tmp/m.stderr" "$tmp/m.err" || {
        echo "$name: unexpected result for $(cat "$tmp/rows") (Core $core, meter $meter)" >&2
        cat "$tmp/c.err" "$tmp/m.err" >&2
        exit 1
    }
    count=$((count+1))
}
refuse() {
    run "$1" "$2"
    : > "$tmp/c.stdout"
    : > "$tmp/m.stdout"
    printf '%s\n' "$3" > "$tmp/c.stderr"
    printf '%s\n' "${4:-$3}" > "$tmp/m.stderr"
    check 1 1
}
# All the successful single calls in this group return the input, except
# the loop that counts down to zero. Some checks outside the entry contract
# remain unknown. Only the interpreter will return an answer in those cases.
returns() {
    run "$1" "$2"
    printf '[%s]\n' "$3" > "$tmp/c.stdout"
    : > "$tmp/c.stderr"
    : > "$tmp/m.stdout"
    : > "$tmp/m.stderr"
    if [ "${4:-}" = undecided ]; then
        printf '%s failed at input [%s]: cannot decide a runtime check within the specification limits\n' \
            "$1" "$2" > "$tmp/m.stderr"
        check 0 1
    else
        printf '%s(%s) = %s\n' "$1" "$2" "$3" > "$tmp/m.stdout"
        check 0 0
    fi
}
unknown() {
    refuse "$1" "$2" "$1 failed at input [$2]: cannot decide $1#entry.precondition.$3"
}
violation() {
    refuse "$1" "$2" "$1 failed at input [0]: $3 does not hold" "$1 failed at input [0]: $domain"
}

count=0
domain='a runtime check does not hold'
fixture decisions
# False entry beats unknown and domain. Without a false entry, the first
# undecided entry wins. A later definite violation beats a domain error.
refuse logic::order 0 'input row 0 violates the precondition of logic::order'
unknown logic::order 2 2
unknown logic::before 0 2
refuse logic::body 0 'logic::body failed at input [0]: logic::body#s0.assert.1 does not hold'
refuse logic::after 0 'logic::after failed at input [0]: logic::after#s0.postcondition.2 does not hold'
returns logic::after 1 1 undecided
for fn in nested eager divided; do returns "logic::$fn" 0 0; done
returns logic::bounded 2 2
refuse logic::plain 0 "logic::plain failed at input [0]: $domain"
refuse logic::invalid 2 "logic::invalid failed at input [2]: $domain"
unknown logic::unresolved_only 0 1
unknown logic::counter 1 1
refuse logic::later 2,1 'logic::later failed at input [1]: cannot decide logic::later#entry.precondition.1'

fixture specifications
unknown limits::through 999 1
unknown limits::ladder 1000 1
unknown limits::exact 500000 1
refuse limits::early 1,0 'input row 1 violates the precondition of limits::early'
for fn in inner failed; do refuse "limits::$fn" 0 "limits::$fn failed at input [0]: $domain"; done
returns limits::local 1000 1000 undecided
returns limits::repeat 1000 0 undecided
returns limits::bad 500000 500000 undecided
returns limits::assertion 500000 500000 undecided
refuse limits::scalar 18446744073709551615 \
    'limits::scalar failed at input [18446744073709551615]: fault limits::scalar#s1.overflow.1' \
    'evaluate: checked call failed for limits::scalar at input row 0'

fixture cases
violation counts::apply 1,0 'counts::ensure#s0.assert.1'
refuse counts::reversed 2 'counts::reversed failed at input [2]: counts::reversed#s3.invariant_entry.1 does not hold' \
    "counts::reversed failed at input [2]: $domain"

fixture nested
# An invalid argument to a callee points at the caller's call site. A
# callee's failed assertion, postcondition or division points at its body.
refuse calls::require_nonzero 2,0 'input row 1 violates the precondition of calls::require_nonzero'
violation calls::call 2,0 'calls::call#s0.precondition.1'
violation calls::twice 2,0 'calls::twice#s0.precondition.1'
refuse calls::checked 2,0 'calls::checked failed at input [0]: calls::checked#s0.assert.1 does not hold'
violation calls::nested 2,0 'calls::checked#s0.assert.1'
refuse calls::ensure_nonzero 2,0 'calls::ensure_nonzero failed at input [0]: calls::ensure_nonzero#s0.postcondition.1 does not hold'
violation calls::promised 2,0 'calls::ensure_nonzero#s0.postcondition.1'
for fn in divide indirect; do
    refuse "calls::$fn" 2,0 "calls::$fn failed at input [0]: fault calls::divide#s0.div_zero.1" \
        "evaluate: checked call failed for calls::$fn at input row 1"
done
unknown calls::uncertain 1 1
returns calls::unknown_call 1 1 undecided
violation calls::check_result 0 'calls::check_result#s2.assert.1'
refuse calls::domain 0 "calls::domain failed at input [0]: $domain"
violation calls::check_domain 0 'calls::check_domain#s2.assert.1'
run calls::indirect 2,4
printf '[6]\n[3]\n' > "$tmp/c.stdout"
printf 'calls::indirect(2) = 6\ncalls::indirect(4) = 3\n' > "$tmp/m.stdout"
: > "$tmp/c.stderr"
: > "$tmp/m.stderr"
check 0 0
test "$count" = 43
echo "Checked the interpreter and meter independently on $count contract and fault cases."
