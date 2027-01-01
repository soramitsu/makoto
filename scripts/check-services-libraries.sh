#!/bin/sh
# Check the services libraries and their dependencies in unreviewed local releases.
#   check-services-libraries.sh [--package NAME | --standalone] [--native] [--sanitize]
# Without a selection it checks every library of services-libraries/libraries.tsv.
# --standalone leaves out the three linked programs iroha, iroha_config and
# iroha_p2p. --native also runs the cases as native code, and --sanitize adds
# AddressSanitizer and ThreadSanitizer on Apple ARM64.
#
# KAMOTSU names the prover (target/makoto/bin/kamotsu), BIN the self-hosted tools
# (target/toolchain), PROOFS a program that libraries/studies/proofs.sh has
# built, and PYTHON the interpreter of libraries/checkout.py.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
here=$root/scripts/services-libraries
studies=$root/libraries/studies
usage() { echo "usage: check-services-libraries.sh [--package NAME | --standalone] [--native] [--sanitize]" >&2; exit 2; }
selected=
standalone=
modes=
while [ "$#" -gt 0 ]; do
    case $1 in
        --package) if [ "$#" -lt 2 ] || [ -z "$2" ] || [ -n "$standalone$selected" ]; then usage; fi; selected=$2; shift ;;
        --standalone) [ -z "$selected" ] || usage; standalone=1 ;;
        --native) [ -n "$modes" ] || modes=--native ;;
        --sanitize) modes=--sanitize ;;
        *) usage ;;
    esac
    shift
done
linked() { case $1 in iroha|iroha_config|iroha_p2p) return 0 ;; esac; return 1; }
if [ -n "$selected" ] && ! cut -f 1 "$here/libraries.tsv" | grep -qxF "$selected"; then
    echo "no library $selected in $here/libraries.tsv" >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-services.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# A build that finishes during the run must not replace the prover.
tool=$work/compiler/bin/kamotsu
sh "$root/toolchain/maintainer/compiler.sh" "${KAMOTSU:-$root/target/makoto/bin/kamotsu}" "$work/compiler"
chmod 555 "$tool"
proofs=${PROOFS:-}
if [ -z "$proofs" ]; then
    proofs=$work/proofs
    sh "$studies/proofs.sh" "$proofs"
fi
case $proofs in /*) ;; *) proofs=$PWD/$proofs ;; esac

check() {
    export=$work/export-$name
    package=$export/$name
    option=--export-services
    [ "$version" != 3 ] || option=--export-release
    "${PYTHON:-python3}" -B "$root/libraries/checkout.py" "$option" "$name" "$export"
    set -- --profile "makoto-linear/$version" --grants "$grants" --tests "$tests"
    [ -z "$modes" ] || set -- "$@" "$modes"
    [ "$world" = - ] || set -- "$@" --world "$world"
    [ "$name" != getrandom ] || set -- "$@" --policy "$package/conformance/Kotowari.toml"
    if linked "$name"; then
        # Start each linked program cold. Only its own witnesses are reused, and
        # neither the coverage report nor the verifier reads them.
        policy=$package/Kotowari.toml
        [ "$name" != iroha ] || policy=$studies/host-callers/diagnostics/client-policy.toml
        set -- "$@" --policy "$policy" --cache "$export/witness-cache" --review "$export/candidate.json"
    fi
    sh "$studies/qualify.sh" "$tool" "$proofs" "$package" "$goals" "$cases" "$@"
    if linked "$name"; then
        sh "$studies/host-callers/contracts/linked.sh" "$tool" "$proofs" "$export" "$name" "$export/candidate.json"
    fi
    case $name in
        iroha_config_base) sh "$studies/configuration/check.sh" compare "$proofs" "$export/coverage.json" ;;
        num_bigint) sh "$root/libraries/conformance/num_bigint/check.sh" "$tool" "$proofs" "$package" "$export/coverage.json" ;;
        iroha_observer_store|tungstenite)
            # These two compare their native program with a peer in Python.
            if [ -n "$modes" ]; then
                . "$studies/prover.sh"
                tmp=$work
                (cd "$package" && isolated "$tool" --message-format json --package conformance build > "$work/build.rows")
                (cd "$package" && isolated "$(command -v "${PYTHON:-python3}")" -E -B conformance/check.py)
            fi ;;
    esac
    edits=$here/$name.tsv
    [ "$name" != itoa ] || edits=$root/libraries/conformance/itoa/controls.tsv
    [ ! -f "$edits" ] || sh "$studies/controls.sh" "$tool" "$proofs" "$package" "$export/coverage.json" "$edits"
    [ "$zero" = - ] || sh "$studies/zero.sh" "$tool" "$proofs" "$package" "$zero"
}

tab=$(printf '\t')
while IFS="$tab" read -r name version goals cases tests grants world zero extra <&3; do
    case $name in ''|'#'*) continue ;; esac
    if [ -z "$zero" ] || [ -n "$extra" ]; then echo "expected eight fields for $name" >&2; exit 1; fi
    [ -z "$selected" ] || [ "$name" = "$selected" ] || continue
    [ -z "$standalone" ] || ! linked "$name" || continue
    check
done 3< "$here/libraries.tsv"
