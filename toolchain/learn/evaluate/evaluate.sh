#!/bin/sh
# Evaluate a saved library. Both programs consume the same normalized
# inputs. Only a complete report (including a missed budget) is published.
set -eu
usage() {
    echo 'usage: evaluate.sh PACKAGE --item MODULE::FN [--as MODULE::FN [--model DIR] [--max-error N]]
                   (--input ROW | --inputs FILE) [--message-format human|json] [--package-review]' >&2
    exit 2
}
fail() { echo "evaluate: $1" >&2; exit 1; }
identifier() { case $1 in ''|[0-9]*|*[!a-zA-Z0-9_]*) return 1 ;; esac; }
qualified() {
    [ "${1#*::}" != "$1" ] && identifier "${1%%::*}" && identifier "${1#*::}"
}
export LC_ALL=C
[ "$#" -gt 0 ] || usage
package=$1
shift
item='' other='' model='' mode='' data='' limit='' format=''
review=''
while [ "$#" -gt 0 ]; do
    if [ "$1" = --package-review ]; then
        [ -z "$review" ] || usage
        review=yes
        shift
        continue
    fi
    [ "$#" -ge 2 ] || usage
    case $2 in ''|--*) usage ;; esac
    case $1 in
        --item) [ -z "$item" ] && qualified "$2" || usage; item=$2 ;;
        --as) [ -z "$other" ] && qualified "$2" || usage; other=$2 ;;
        --model) [ -z "$model" ] || usage; model=$2 ;;
        --input) [ -z "$mode" ] || usage; mode=single; data=$2 ;;
        --inputs) [ -z "$mode" ] || usage; mode=batch; data=$2 ;;
        --message-format)
            [ -z "$format" ] || usage
            case $2 in human|json) format=$2 ;; *) usage ;; esac ;;
        --max-error)
            [ -z "$limit" ] || usage
            digits=${2#[+-]}
            case $digits in ''|*[!0-9]*) usage ;; esac
            [ "${#digits}" -le 65536 ] || usage
            limit=${digits#"${digits%%[!0]*}"}
            limit=${limit:-0}
            case $2 in -*) [ "$limit" = 0 ] || usage ;; esac ;;
        *) usage ;;
    esac
    shift 2
done
[ -n "$item" ] && [ -n "$mode" ] || usage
[ -n "$other" ] || [ -z "$limit$model" ] || usage
[ -z "$review" ] || [ "$format" = json ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tools=${MAKOTO_TOOLS:-$root/target/toolchain}
for name in seed checked package; do
    [ -x "$tools/makoto-$name" ] || fail "missing makoto-$name in $tools"
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/evaluate.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
parts=${EVALUATE_PARTS:-}
if [ -z "$parts" ]; then
    parts=$tmp/parts
    sh "$here/build.sh" "$tools/makoto-seed" "$parts"
fi
[ -x "$parts/meter" ] && [ -x "$parts/failure" ] || fail 'rebuild the evaluation helpers for metered calls'
if [ -n "$review" ]; then
    review=${LEARN_REVIEW_TOOL:-}
    if [ -z "$review" ]; then
        review=$tmp/review
        sh "$here/../review/build.sh" "$tools/makoto-seed" "$review"
    fi
fi

# The qualified reader lacks named BigInt and BigUint literals. Only
# a package declaring such a constant can need the private reader.
# Use the same checked compiler for the source and its generated call.
constants=${LEARN_CONSTANT_TOOLS:-}
check_source() {
    reader=$tools/makoto-checked
    if ! "$reader" < "$1.source" > /dev/null 2> "$1.diagnostic"; then
        if ! grep -Eq 'const[[:space:]]+[A-Za-z_][A-Za-z0-9_]*[[:space:]]*:[[:space:]]*Big(Int|Uint)[[:space:]]*=' "$1.source"; then
            cat "$1.diagnostic" >&2
            return 1
        fi
        if [ -z "$constants" ]; then
            constants=$tmp/constants
            sh "$here/../../maintainer/learner-examples/build.sh" "$tools/makoto-seed" "$constants" check constants >&2 || return 1
        fi
        reader=$constants/checked
        "$reader" < "$1.source" > /dev/null || return 1
    fi
}

# Check the exact locked source before the linker adds the measurement
# entry point. Both calls in one package reuse the same checked snapshot.
snapshot() {
    "$tools/makoto-package" lock "$1" > "$2.lock" || fail "cannot lock $1"
    "$tools/makoto-package" locked "$1" "$2.lock" > "$2.source" || fail "cannot read locked package $1"
    check_source "$2" || fail "cannot check $1"
    read -r version pin < "$2.lock"
    [ "$version" = makoto-seed/1 ] || fail "unsupported source lock"
    printf '%s' "${pin#sha256:}" > "$2.pin"
    if [ -n "$review" ]; then
        # The helper matches the raw resolver log against this exact
        # lock before it also reads policies and builds the inventory.
        [ ! -L "$1" ] || fail 'expected a library directory'
        directory=$(CDPATH='' cd "$1" && pwd -P) || fail "cannot open $1"
        identity=$("$review" "$directory" "$2.lock" --identity) || fail "cannot identify $1"
        printf ':%s' "$identity" >> "$2.pin"
    fi
}
link_item() {
    "$parts/link" "$2" "$parts/runner.mkt" < "$1.source" > "$3.frame" || fail "cannot measure $2"
    { read -r features && read -r outputs; } < "$3.frame"
    sed 1,2d "$3.frame" > "$3.input"
}
compile_call() {
    # Check the generated call with the original reader first. The private
    # compiler sees those same bytes and instruments the reached path.
    "$3" < "$1.input" > /dev/null || fail "cannot check the call to $2"
    "$parts/meter" < "$1.input" > "$1.c" || fail "cannot meter the call to $2"
    grep -Fxq '#define MAKOTO_LEARN_METER 3' "$1.c" ||
        fail 'rebuild the evaluation helpers for specification decisions'
    prefix=$1
    set --
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$prefix.c" -o "$prefix" || fail "cannot compile the checked call"
}
measure() {
    prefix=$1 name=$2
    result=0
    "$prefix" < "$tmp/rows" > "$prefix.out" 2> "$prefix.err" || result=$?
    case $result in
        0) return ;;
        101) reason=trap ;;
        102) reason=precondition ;;
        103) reason=check ;;
        104) reason=steps ;;
        105) reason="check_$name#s$(cat "$prefix.err")" ;;
        107) reason=depth ;;
        108) reason="unknown_$(cat "$prefix.err")" ;;
        109) reason=undecided ;;
        *) cat "$prefix.err" >&2; fail "checked call failed for $name" ;;
    esac
    # exit() flushes complete results. The next input is the failing row.
    rows=$(wc -l < "$prefix.out")
    "$parts/failure" "$name" "$xs" "$tmp/rows" "$((rows + 0))" "$reason" || exit 1
    fail "checked call failed for $name"
}
snapshot "$package" "$tmp/a"
original_reader=$reader
link_item "$tmp/a" "$item" "$tmp/a"
xs=$features ys=$outputs
if [ "$mode" = single ]; then
    printf '%s' "$data" | "$parts/rows" single "$xs" > "$tmp/rows"
else
    [ -f "$data" ] && [ ! -L "$data" ] || fail "expected a regular --inputs file"
    "$parts/rows" batch "$xs" "$data" > "$tmp/rows"
fi
actual=- saved=-
if [ -n "$other" ]; then
    source=$tmp/a
    if [ -n "$model" ]; then source=$tmp/b; snapshot "$model" "$source"; fi
    link_item "$source" "$other" "$tmp/b"
    [ "$xs" = "$features" ] && [ "$ys" = "$outputs" ] ||
        fail "$item and $other need matching input and output coordinates"
    saved=$(cat "$source.pin")
    actual=$tmp/b.out
    # The checked builds are independent. Wait for both before executing
    # either function, then check all original rows before the comparison.
    compile_call "$tmp/a" "$item" "$original_reader" & original_job=$!
    compile_call "$tmp/b" "$other" "$reader" & learned_job=$!
    failed=0
    wait "$original_job" || failed=1
    wait "$learned_job" || failed=1
    [ "$failed" = 0 ] || exit 1
else
    compile_call "$tmp/a" "$item" "$original_reader"
fi
measure "$tmp/a" "$item"
if [ -n "$other" ]; then measure "$tmp/b" "$other"; fi
status=0
"$parts/report" "${format:-human}" "$item" "${other:--}" "${limit:--}" "$xs" "$ys" \
    "$tmp/rows" "$tmp/a.out" "$actual" "$(cat "$tmp/a.pin")" "$saved" > "$tmp/report" || status=$?
case $status in
    0|1) cat "$tmp/report"; exit "$status" ;;
    *) fail 'could not compare complete results' ;;
esac
