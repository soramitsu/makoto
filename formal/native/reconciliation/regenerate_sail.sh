#!/bin/sh
# Stage authenticated inputs, launch the caller's Sail installation in an
# isolated environment, and bind the input and output reports to the run.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --arm DIR --release SAIL_019_TBZ --sail FILE --plugins DIR --z3 FILE --out NEW_DIR [--no-constant-fold]"
}
invalid() { usage >&2; exit 2; }
fail() { echo "$*" >&2; exit 1; }
arm='' release='' sail='' plugins='' solver='' out='' profile=fixed
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --no-constant-fold) profile=no-fold; shift; continue ;;
        --arm|--release|--sail|--plugins|--z3|--out)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --arm=*|--release=*|--sail=*|--plugins=*|--z3=*|--out=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case "$opt" in
        --arm) arm=$value ;;
        --release) release=$value ;;
        --sail) sail=$value ;;
        --plugins) plugins=$value ;;
        --z3) solver=$value ;;
        --out) out=$value ;;
    esac
done
test -n "$arm" && test -n "$release" && test -n "$sail" && test -n "$plugins" &&
    test -n "$solver" && test -n "$out" || invalid
case "${arm%/}" in */src) arm=${arm%/}; arm=${arm%/src} ;; esac
sail=$(realpath "$sail")
solver=$(realpath "$solver")
test -x "$sail" && test -x "$solver" || fail 'missing Sail or Z3'
mkdir -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
root=$out/arm-v9.4-a
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reader() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    printf '%s\n' "$work/$1/target/debug/$1"
}
if [ -z "${ARM_SOURCES:-}" ]; then ARM_SOURCES=$(reader arm_sources); fi
if [ -z "${SAIL_LIBRARY:-}" ]; then SAIL_LIBRARY=$(reader sail_library); fi
if [ -z "${SAIL_GENERATION:-}" ]; then SAIL_GENERATION=$(reader sail_generation); fi
export SAIL_LIBRARY
"$ARM_SOURCES" stage new "$arm" "$root" >"$work/arm.json"
sh "$here/sail_library/stage.sh" "$release" "$out/lib" >"$work/release.json"
parent=$root
while :; do
    test ! -e "$parent/sail_config.json" || fail 'implicit Sail config in ancestor directory'
    test "$parent" != / || break
    parent=$(dirname "$parent")
done
mkdir "$out/plugins" "$out/tools" "$out/tmp" "$out/home"
ln -s "$solver" "$out/tools/z3"
printf '%s\000' "$sail" "$solver" >"$work/tools"
for kind in c coq doc latex lean lem ocaml output smt sv; do
    name=sail_plugin_$kind.cmxs
    plugin=$(realpath "$plugins/$name")
    test -f "$plugin" || fail "missing plugin $name"
    ln -s "$plugin" "$out/plugins/$name"
    printf '%s\000' "$plugin" >>"$work/tools"
done
"$SAIL_GENERATION" tools "$work" >"$work/initial.json"
invoke() (
    cd "$root"
    env -i PATH="$out/tools:/bin:/usr/bin" HOME="$out/home" TMPDIR="$out/tmp" \
        SAIL_DIR="$out" SAIL_PLUGIN_DIR="$out/plugins" LC_ALL=C "$@"
)
query() {
    invoke "$@" >"$work/reply" || return 1
    "$SAIL_GENERATION" reply "$work"
}
version=$(query "$sail" -version)
directory=$(query "$sail" -dir)
case "$directory" in /*) ;; *) directory=$root/$directory ;; esac
test "$(realpath "$directory")" = "$out" || fail 'wrong Sail library'
solver_version=$(query z3 --version)
printf '%s' "$version" >"$work/version"
printf '%s' "$solver_version" >"$work/solver"
"$ARM_SOURCES" command "$profile" "$root" >"$work/command"
test ! -e "$root/z3_problems" && test -z "$(ls -A "$root/c")" || fail 'nonempty build cache'
"$SAIL_GENERATION" inputs "$work" "$out"
command=$(cat "$work/command")
printf '%s %s\n%s\n' "$version" "$solver_version" "$command"
# The command comes from a pinned Makefile and was checked against the
# selected pass sequence. Only plain word splitting is allowed.
set -f
# shellcheck disable=SC2086
set -- $command
test "$1" = sail
shift
(set -C; invoke "$sail" "$@" >"$out/build.log" 2>&1) || fail "Sail failed, see $out/build.log"
"$ARM_SOURCES" inspect new "$root" >"$work/observed.json"
cmp "$work/arm.json" "$work/observed.json"
hash=$("$SAIL_GENERATION" generation "$work" "$out")
printf '%s %s\n' "$hash" "$root/c/armv9.c"
