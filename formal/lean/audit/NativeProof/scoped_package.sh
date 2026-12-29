#!/usr/bin/env bash
# Exercise the selected toolchain with Lean hidden, including release replay,
# false assertions and the original and normalized terms in open-goal exports.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)/scoped_package
usage() { echo "usage: $0 --kamotsu PATH --makotoc PATH"; }
kamotsu=''
makotoc=''
while (( $# )); do
    case "$1" in
        --kamotsu|--makotoc)
            [[ $# -ge 2 ]] || { usage >&2; exit 2; }
            if [[ $1 == --kamotsu ]]; then kamotsu=$2; else makotoc=$2; fi
            shift ;;
        --kamotsu=*) kamotsu=${1#*=} ;;
        --makotoc=*) makotoc=${1#*=} ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
[[ -f $kamotsu && -x $kamotsu && -f $makotoc && -x $makotoc ]] || { usage >&2; exit 2; }
kamotsu=$(realpath "$kamotsu")
makotoc=$(realpath "$makotoc")
work=$(mktemp -d "${TMPDIR:-/tmp}/scoped-package.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/home"
if [[ -z ${SCOPED_PACKAGE:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-$kamotsu}" --package "$work" build >&2
    SCOPED_PACKAGE=$work/target/debug/scoped_package
fi

# Archived toolchains may predate local rehearsal flags. Select the flag
# once from the help text, without retrying a failed release.
help_text=$("$kamotsu" --help 2>&1)
rehearsal=''
if [[ $help_text =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then rehearsal=--unreviewed; fi

# Keep absolute host-tool directories, excluding every directory which
# could resolve Lean, Lake or elan. Run the fixtures in a clean environment.
IFS=: read -r -a paths <<< "$PATH"
search=''
for dir in "${paths[@]}"; do
    [[ $dir == /* && -d $dir ]] || continue
    if [[ -x $dir/lean || -x $dir/lake || -x $dir/elan ]]; then continue; fi
    search=${search:+$search:}$dir
done
run() {
    local expected=$1 pkg=$2 status=0
    shift 2
    (cd "$pkg" && env -i HOME="$work/home" PATH="$search" ELAN_HOME="$work/absent-elan" \
        KAMOTSU_EVIDENCE_CACHE=off "$@") > "$work/stdout" 2> "$work/stderr" || status=$?
    if (( status != expected )); then
        echo "$* exited $status, expected $expected" >&2
        cat "$work/stdout" "$work/stderr" >&2
        exit 1
    fi
}
reject() {
    run 1 "$bad" "$@"
    if [[ -s $work/stdout ]] || ! "$SCOPED_PACKAGE" diagnostic "$name" "$work/stderr"; then
        cat "$work/stdout" "$work/stderr" >&2
        exit 1
    fi
}
verify() {
    local artifact=$1/target/release/scoped_contract
    run 0 "$1" "$kamotsu" verify ${rehearsal:+"$rehearsal"} "$artifact.ofuda" "$artifact"
}
for name in scoped mixed recursive; do
    folder=$work/$name
    good=$folder/good
    bad=$folder/bad
    locked=$folder/locked
    for pkg in "$good" "$bad" "$locked"; do
        mkdir -p "$pkg/src"
        cp "$here/fixtures/manifest.toml.in" "$pkg/Kamotsu.toml"
    done
    cp "$here/fixtures/$name.mkt.in" "$good/src/main.mkt"
    cp "$good/src/main.mkt" "$locked/src/main.mkt"
    "$SCOPED_PACKAGE" change "$name" "$good/src/main.mkt" > "$bad/src/main.mkt"
    run 0 "$good" "$makotoc" check "$good"
    for command in check build run; do run 0 "$good" "$kamotsu" "$command"; done
    [[ -f $good/target/debug/scoped_contract ]] || exit 1
    run 0 "$good" "$kamotsu" build --release ${rehearsal:+"$rehearsal"}
    release=$good/target/release
    "$SCOPED_PACKAGE" certificate "$name" "$release/scoped_contract.ofuda"
    # target/release can point to a content-addressed directory. Snapshot
    # its contents before verification so the rebuild compares actual bytes.
    cp -RH "$release" "$folder/snapshot"
    cp "$good/Kamotsu.lock" "$folder/lock"
    verify "$good"
    cp "$folder/lock" "$locked/Kamotsu.lock"
    run 0 "$locked" "$kamotsu" build --release ${rehearsal:+"$rehearsal"} --locked
    verify "$locked"
    cmp "$folder/lock" "$locked/Kamotsu.lock"
    diff -rq "$folder/snapshot" "$(realpath "$locked/target/release")"
    reject "$makotoc" check "$bad"
    reject "$makotoc" emit-c "$bad"
    for command in check build run; do reject "$kamotsu" "$command"; done
    [[ ! -e $bad/target/debug/scoped_contract ]] || exit 1
    run 1 "$bad" "$kamotsu" prove --export "$folder/open"
    requests=("$folder/open/"*.json)
    [[ ${#requests[@]} == 1 && -f ${requests[0]} ]] || exit 1
    "$SCOPED_PACKAGE" request "$name" "${requests[0]}"
done
