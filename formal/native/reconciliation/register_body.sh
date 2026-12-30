#!/bin/sh
# Makoto checks the inputs and builds the source packets. Keep the two
# external proof tools and the optional independent C observation here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: register_body.sh --sail FILE --snapshot FILE --lean-bin DIR --out NEW_DIR [--controls] [--runtime DIR --gmp DIR]'
}
invalid() { usage >&2; exit 2; }
sail='' snapshot='' tools='' out='' runtime='' gmp='' controls=no
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) controls=yes; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $opt in
        --sail) sail=$value ;;
        --snapshot) snapshot=$value ;;
        --lean-bin) tools=$value ;;
        --out) out=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        *) invalid ;;
    esac
done
test -n "$sail" && test -n "$snapshot" && test -n "$tools" && test -n "$out" || invalid
if { test -n "$runtime" && test -z "$gmp"; } || { test -z "$runtime" && test -n "$gmp"; }; then
    echo 'pass --runtime and --gmp together' >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
"$tools/lean" --version >"$work/version"
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
audit=${REGISTER_AUDIT:-$(tool register_audit)}
"$audit" version "$work" >/dev/null || { echo 'requires Lean 4.30.0' >&2; exit 1; }
mkdir "$out"
snap=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
"$snap" register "$sail" "$(dirname "$sail")" "$work"
"$snap" snapshot "$snapshot" "$work"
gzip -dc "$work/armv9.c.gz" >"$work/model"
"$snap" model "$work/model" "$work"

body=${BODY_PROGRAMS:-$(tool body_programs)}
grammar=$here/body_programs
"$body" register-parts "$grammar/register-sections.json" "$work/v8_base.sail" \
    "$work/prelude.sail" "$work/armv9.c" "$work/stubs.sail" >"$work/parts"
for name in vector_sail.c vector_continuous.h; do
    "$audit" adapter "$here" "$name" >"$work/$name"
    "$body" adapter "$work/$name" >/dev/null
done
registers=${REGISTER_PROGRAMS:-$(tool register_programs)}
read_registers() {
    "$registers" "$1" "$2" "$here/register_programs/wrappers.json" "$here/register_programs/procedures.json"
}
read_registers project "$work/parts" >"$work/projection"
"$audit" bodies "$work" >"$work/bodies"
"$body" register-module "$work/bodies" >"$work/RegisterBodyObserved.lean"
if test "$controls" = yes; then
    edits=$grammar/register-edits.json
    "$body" changes "$work/parts" "$edits" >"$work/changed"
    read_registers controls "$work/changed" >"$work/models"
    "$audit" changes "$work" >"$work/cases"
    "$body" register-controls "$work/cases" "$edits" >"$work/controls"
    count=5
    cases=33
else
    printf '[]' >"$work/controls"
    count=4
    cases=0
fi
"$audit" files "$work" "$here" >"$work/files"
echo "Rechecking $count modules in $out"
kernel=${KERNEL_BUNDLE:-$(tool kernel_bundle)}
mkdir "$out/lean"
"$kernel" plan "$work/files" "$out/lean" >"$out/lean/plan"
export LEAN_NUM_THREADS=1
(cd "$out/lean" && sh "$here/kernel_bundle/replay.sh" "$tools" 1 131072) >"$work/completed"
"$audit" complete "$work" "$out/lean" >/dev/null
"$audit" axioms "$work" "$out/lean" >"$work/check"
"$body" axioms "$work/check" >/dev/null
if test "$controls" = yes; then
    "$audit" controls "$work" "$out/lean" >"$work/check"
    "$body" axioms "$work/check" >/dev/null
fi

if test -n "$runtime"; then
    echo 'Compiling and probing the pinned C snapshot.'
    probe=$out/probe
    mkdir "$probe"
    "$snap" runtime "$runtime" "$probe"
    mv "$work/armv9.c" "$work/arm_snapshot.h" "$probe/"
    cp "$work/vector_sail.c" "$probe/"
    "$audit" adapter "$here" register_body_probe.c >"$probe/probe.c"
    (
        cd "$probe"
        clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c
        clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 -o probe probe.c armv9.o \
            elf.c rts.c sail.c sail_failure.c -L "$gmp/lib" -lgmp -lz
        ./probe
    ) >"$work/observations"
    "$registers" probe "$work/observations" >"$work/probe"
    echo 'Checked all 704 register, width and part combinations in C.'
else
    printf null >"$work/probe"
fi
"$audit" report "$work" >"$work/report"
mv "$work/report" "$out/report.json"
echo "Verified 5 helper pairs, 15 facts and $cases controls."
