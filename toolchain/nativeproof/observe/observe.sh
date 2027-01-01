#!/bin/sh
# Write what the checker of native proofs reads and computes for a package,
# as JSON for an independent reader (main.mkt).
#
#   observe.sh identity --output FILE SOURCE [--goal ID] [--goals FILE [--selector NAME]]
#   observe.sh syntax --output FILE SOURCE
#   observe.sh replay --output FILE SOURCE --goal ID --evidence FILE (--archive FILE | --build HEX)
#   observe.sh replay --output FILE SOURCE --goal ID --archive FILE
#   observe.sh replay --output FILE SOURCE --goal ID --selector NAME --witness FILE
#   observe.sh receipts --output FILE SOURCE --archive FILE
#   observe.sh frames --output FILE SOURCE
#   observe.sh printer --output FILE
#
# SOURCE is --package DIR, whose Core comes from `makotoc emit-core`, or
# --core FILE with --language 1|2 and, for makoto-linear/5, --closed-tests.
# --archive names a release. Evidence binds the build of its checker, which
# comes from the release or from --build. Without --evidence the evidence of
# the goal is that of the release. --selector searches for evidence with one
# translation and leaves it in the file of --witness. It names the observer as
# its build unless --archive or --build is given, so no verifier accepts it.
# After a refusal the status is 1 and there is no output file.
#
# PROOF_OBSERVE and MAKOTOC name finished programs. Without them they are
# built with MAKOTO_SEED. PROOF_KERNEL names the Core of the arithmetic checker.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
usage() { sed -n '5,12s/^# *//p' "$0" >&2; exit 2; }
[ "$#" -ge 1 ] || usage
what=$1
shift
output= package= core= language= closed= goal= goals= selector= evidence= witness= archive= build=
while [ "$#" -gt 0 ]; do
    case $1 in
        --closed-tests) closed=1; shift; continue ;;
        --output|--package|--core|--language|--goal|--goals|--selector|--evidence|--witness|--archive|--build) ;;
        *) echo "observe.sh: unknown option $1" >&2; usage ;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "observe.sh: missing value for $1" >&2; usage; }
    case $1 in
        --output) output=$2 ;; --package) package=$2 ;; --core) core=$2 ;; --language) language=$2 ;;
        --goal) goal=$2 ;; --goals) goals=$2 ;; --selector) selector=$2 ;; --evidence) evidence=$2 ;;
        --witness) witness=$2 ;; --archive) archive=$2 ;; --build) build=$2 ;;
    esac
    shift 2
done
[ -n "$output" ] || usage
case $what in
    printer) [ -z "$package$core$language$closed" ] || usage ;;
    identity|syntax|replay|receipts|frames)
        [ -z "$package" ] || [ -z "$core" ] || usage
        [ -n "$package$core" ] || usage
        [ -n "$core" ] || [ -z "$language$closed" ] || usage ;;
    *) usage ;;
esac
case $what:${selector:+selector}:${witness:+witness} in
    replay:selector:witness) [ -z "$evidence" ] || usage ;;
    replay:selector:|*:*:witness) usage ;;
esac
# A stale result never passes for the answer.
rm -f "$output"
if [ -n "$witness" ]; then rm -f "$witness"; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-observe-run.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$root/formal/lean/audit/NativeProof/production/tools.sh"
if [ -z "${PROOF_OBSERVE:-}" ]; then
    seed=$(production_seed)
    MAKOTO_SEED=$seed sh "$here/build.sh" "$work/proof-observe" >&2
    PROOF_OBSERVE=$work/proof-observe
fi
if [ -n "$package" ]; then
    manifest=$package/Kamotsu.toml
    language=$(sed -n 's/^makoto *= *"0\.\([12]\)\.[0-9]*" *$/\1/p' "$manifest")
    # Closed tests need the profile of the root manifest. A lock with another
    # known profile keeps its goals.
    if [ "$language" = 2 ] && grep -q '^proof_profile *= *"makoto-linear/5" *$' "$manifest"; then
        closed=1
        if [ -f "$package/Kamotsu.lock" ]; then
            recorded=$(sed -n 's/^saniwa_profile *= *"\(.*\)" *$/\1/p' "$package/Kamotsu.lock")
            case $recorded in makoto-linear/[1-4]|saniwa/0.1) closed= ;; esac
        fi
    fi
    production_makotoc
    core=$work/program.core
    # The front end alone reads the standard library from a directory. The
    # makotoc of a distribution contains it and has no such option.
    case $("$MAKOTOC" --help 2>&1 || :) in
        *--std*) "$MAKOTOC" emit-core --std "$root/std" "$package" > "$core" ;;
        *) "$MAKOTOC" emit-core "$package" > "$core" ;;
    esac
fi
if [ "$what" != printer ]; then
    case $language in 1|2) ;; *) echo "observe.sh: unknown language version of ${package:-$core}" >&2; exit 1 ;; esac
fi
kernel=${PROOF_KERNEL:-$root/formal/lean/audit/NativeProof/scalar_sources/fixture/core.json}
# observe NEW_FILE MODE [OPTION ...]: the answer of one run, or no file.
observe() {
    answer=$1
    shift
    if [ "$1" != printer ]; then set -- "$@" "--rules=$language" ${closed:+--closed-tests} "$core"; fi
    "$PROOF_OBSERVE" "$@" > "$work/answer" || { echo "observe.sh: no answer for $what" >&2; exit 1; }
    mv "$work/answer" "$answer"
}
if [ "$what" = replay ] && [ -n "$selector" ]; then
    if [ -z "$archive$build" ]; then
        if command -v sha256sum >/dev/null; then build=$(sha256sum < "$PROOF_OBSERVE"); else build=$(shasum -a 256 < "$PROOF_OBSERVE"); fi
        build=${build%% *}
    fi
    observe "$witness" witness "--goal=$goal" "--selector=$selector" ${archive:+"--archive=$archive"} ${build:+"--build=$build"}
    evidence=$witness
    selector=
fi
set -- "$what"
case $what in replay|receipts) set -- "$@" "--kernel=$kernel" ;; esac
observe "$output" "$@" ${goal:+"--goal=$goal"} ${goals:+"--goals=$goals"} ${selector:+"--selector=$selector"} \
    ${evidence:+"--evidence=$evidence"} ${archive:+"--archive=$archive"} ${build:+"--build=$build"}
