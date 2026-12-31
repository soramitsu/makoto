#!/bin/sh
# Check the search for native evidence.
#   check.sh COMPILER [NAME ...]
# The names are the programs of toolchain/nativeproof/evidence, by default
# all of them. For each program the search has to produce the evidence that
# the reference archived for its release, byte for byte. Set KEEP to a
# directory to keep the programs between runs, and OPTIMIZE for the flags of
# their C compiler.
set -eu
compiler=${1:?usage: check.sh COMPILER [NAME ...]}
shift
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
proof=$root/toolchain/nativeproof
cores=$root/crates/makoto-core/tests/golden
audited=$root/formal/lean/audit/NativeProof/scalar_sources/fixture/core.json
[ "$#" -gt 0 ] || set -- codec divrem fill ledger mask search transfer
tmp=$(mktemp -d "${TMPDIR:-/tmp}/nativesearch.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
fail() { echo "nativesearch: $*" >&2; exit 1; }

# The modules of the replay, as its own check lists them.
list() { sed -n "s/^$1=\"\(.*\)\"\$/\1/p" "$proof/check.sh"; }
modules() { prefix=$1; shift; for m do printf 'toolchain/%s%s ' "$prefix" "$m"; done; }
if [ ! -x "$bin/native-search" ]; then
    # shellcheck disable=SC2046
    (cd "$root" && sh toolchain/build-tool.sh "$compiler" toolchain/nativesearch/main.mkt "$bin/native-search" \
        --tests "$bin/native-search-tests" --std "$(list standard)" -- $(list core) \
        $(modules interp/int_ $(list interpreter)) $(modules obligations/ob_ $(list generator) $(list definitions)) \
        $(modules certify/cert_ $(list evidence)) $(modules nativeproof/np_ $(list rules) base check codec) \
        $(modules nativesearch/ns_ eliminate simplex witness tree search))
fi
"$bin/native-search-tests"
echo "nativesearch: unit tests passed"

one() {
    head -n 1 "$proof/evidence/$1.txt" > "$tmp/$1.build"
    status=0
    "$bin/native-search" "$audited" "$tmp/$1.build" "$cores/$1.core.json" > "$tmp/$1.txt" 2> "$tmp/$1.err" || status=$?
    if ! cmp -s "$tmp/$1.txt" "$proof/evidence/$1.txt"; then
        diff "$proof/evidence/$1.txt" "$tmp/$1.txt" | cut -c1-600 | head -20 >&2
        cat "$tmp/$1.err" >&2
        fail "$1 has other evidence than the reference"
    fi
    [ "$status" = 0 ] || fail "$1 ended with $status"
}
running=
for name do one "$name" & running="$running $name:$!"; done
bad=
for r in $running; do
    if wait "${r#*:}"; then echo "nativesearch: ${r%:*} has the evidence of the reference ($(($(wc -l < "$proof/evidence/${r%:*}.txt")-1)) obligations)"
    else bad="$bad ${r%:*}"; fi
done
[ -z "$bad" ] || fail "different:$bad"

# A search needs the audited checker, and an identity that exists.
head -n 1 "$proof/evidence/mask.txt" > "$tmp/build"
refused() { if "$bin/native-search" "$@" > "$tmp/out" 2>&1; then fail "accepted: $*"; fi; }
refused "$cores/mask.core.json" "$tmp/build" "$cores/mask.core.json"
grep -q 'the arithmetic checker is not the audited one' "$tmp/out" || fail "another refusal of a changed checker"
refused --id=mask::absent "$audited" "$tmp/build" "$cores/mask.core.json"
grep -q 'there is no such obligation' "$tmp/out" || fail "another refusal of an unknown identity"
echo "nativesearch: a changed checker and an unknown obligation are refused"
