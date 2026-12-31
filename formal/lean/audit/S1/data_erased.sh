#!/bin/sh
# Rebuild the erasure proofs from source or reuse a complete, byte-checked
# parent closure. The independent observers receive only compiler output.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() {
    echo "usage: sh data_erased.sh --work NEW_DIR --compiler MAKOTOC --echo ECHO_JSON [--jobs N] [--proof CHECKED_DIR] [--releases]"
}
fail() { echo "$*" >&2; exit 1; }
absolute() {
    dir=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P) || return 1
    printf '%s/%s\n' "$dir" "$(basename "$1")"
}

jobs=2 releases=no work='' compiler='' echo_core='' proof=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --releases) releases=yes; shift; continue ;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || { usage >&2; exit 2; }
    case "$1" in
        --work) work=$2 ;;
        --compiler) compiler=$2 ;;
        --echo) echo_core=$2 ;;
        --jobs) jobs=$2 ;;
        --proof) proof=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$compiler" ] && [ -n "$echo_core" ] || { usage >&2; exit 2; }
case "$jobs" in *[!0-9]*|'') fail 'expected a positive worker count' ;; esac
[ "$jobs" -gt 0 ] || fail 'expected a positive worker count'
work=$(absolute "$work")
case "$work" in
    "$root/crates/"*) fail 'work inside crates' ;;
    "$root/std/"*) fail 'work inside std' ;;
esac
mkdir "$work"
if [ -n "$proof" ]; then proof=$(CDPATH='' cd -- "$proof" && pwd -P); fi
compiler=$(absolute "$compiler")
echo_core=$(absolute "$echo_core")
[ -x "$compiler" ] && [ -f "$echo_core" ] || fail 'missing compiler or echo Core'
if [ "$releases" = yes ]; then
    tool=$(command -v "${KAMOTSU:-kamotsu}") || fail 'missing Kamotsu'
    KAMOTSU=$(absolute "$tool")
    export KAMOTSU
fi
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=$(absolute "${S1_PACKAGE:-$(build s1_package)}")
calls=$(absolute "${S1_CALLS:-$(build s1_calls)}")
erased=$(absolute "${S1_ERASED:-$(build s1_erased)}")
logs=$work/logs
mkdir "$logs"
if [ "$releases" = yes ]; then
    printf '%s\n' "$compiler" "$KAMOTSU" >"$logs/tools"
    "$erased" snapshot "$logs/tools" >"$logs/tools-before"
fi
for plan in parents roots targets slots fixtures probes; do
    "$erased" plan "$plan" >"$logs/$plan"
done
"$package" collect "$logs/parents" "$here" "$work" >"$logs/all"
: >"$logs/reused"
if [ -n "$proof" ]; then
    # A cache may cover only an earlier layer. Rebuild everything above it.
    if [ -f "$proof/DataPackageFiles.olean" ] && [ -f "$proof/DataPackageLaws.olean" ] &&
       [ -f "$proof/DataLemmaQuestions.olean" ]; then
        cp "$logs/all" "$logs/reused"
    else
        level=base
        if [ -f "$proof/DataPackageFiles.olean" ]; then level=files
        elif [ -f "$proof/DataPackage.olean" ]; then level=package
        fi
        "$erased" plan "$level" >"$logs/base"
        "$package" collect "$logs/base" "$here" "$work" >"$logs/reused"
    fi
    while read -r _module rel; do
        cmp "$proof/$rel" "$work/$rel" || fail "changed parent $rel"
        obj=${rel%.lean}.olean
        [ -f "$proof/$obj" ] || fail "missing parent object $rel"
        ln -s "$proof/$obj" "$work/$obj"
    done <"$logs/reused"
fi

"$erased" lean "$here/DataGoalVM.lean" >"$work/ErasedPrinter.lean"
{ cat "$logs/roots"; echo ErasedPrinter; } >"$logs/schedule"
"$package" layers "$logs/schedule" "$here" "$work" >"$logs/order"
"$erased" layers "$logs/order" "$logs/reused" >"$logs/layers"
"$erased" modules "$logs/order" "$logs/all" >"$logs/modules"
"$calls" theorems "$logs/roots" "$logs/modules" "$logs/targets" >"$logs/check.lean"
cd "$work"
find . -type f -name '*.lean' -print >"$logs/lean-files"
"$erased" snapshot "$logs/lean-files" >"$logs/lean-inputs"
sh "$root/formal/native/s1_package/replay.sh" "$work" "$logs" "$jobs"
"$erased" snapshot "$logs/lean-files" >"$logs/lean-after"
cmp "$logs/lean-inputs" "$logs/lean-after" || fail 'changed Lean input'
cat "$logs/audit"

# Raw.little recurses over the Core bytes on Lean's main thread.
stack=$(ulimit -Ss)
hard=$(ulimit -Hs)
wanted=131072
if [ "$hard" != unlimited ] && [ "$hard" -lt "$wanted" ]; then wanted=$hard; fi
if [ "$stack" != unlimited ] && [ "$stack" -lt "$wanted" ]; then ulimit -Ss "$wanted"; fi

: >"$logs/cores"
compile() {
    name=$1
    mkdir -p "$name/src"
    if [ "$#" -eq 2 ]; then
        "$erased" manifest "$name" >"$name/Kamotsu.toml"
        cp "$here/$2.mkt" "$name/src/main.mkt"
    else
        cp "$root/$folder/Kamotsu.toml" "$name/"
        (cd "$root/$folder" && find src -type f -name '*.mkt' -print) >"$logs/$name-files"
        while IFS= read -r rel; do
            mkdir -p "$name/$(dirname "$rel")"
            cp "$root/$folder/$rel" "$name/$rel"
        done <"$logs/$name-files"
    fi
    find "$name" -type f -print >"$logs/package"
    "$erased" snapshot "$logs/package" >"$logs/before"
    "$compiler" emit-core "$work/$name" >"$logs/raw"
    "$erased" snapshot "$logs/package" >"$logs/after"
    cmp "$logs/before" "$logs/after" || fail "source changed during compilation of $name"
    "$erased" core "$logs/raw" >"$name.json"
    echo "$work/$name.json" >>"$logs/cores"
}
for folder in libraries/prost examples/0.2/amount; do compile "${folder##*/}"; done
while read -r fixture source; do compile "$fixture" "$source"; done <"$logs/fixtures"
# A ghost assumption in place of the source assertion must be rejected
# during compilation. Check both diagnostics before collecting any rows.
mkdir -p ghostrefusal/src
"$erased" manifest ghostrefusal >ghostrefusal/Kamotsu.toml
"$erased" refusal "$here/DataErasedStrengthen.mkt" >ghostrefusal/src/main.mkt
if "$compiler" emit-core "$work/ghostrefusal" >"$logs/refusal-core" 2>"$logs/refusal-errors"; then
    fail 'compiler accepted a ghost assumption'
fi
if ! grep -q K0203 "$logs/refusal-errors" || ! grep -q K0208 "$logs/refusal-errors"; then
    fail 'unexpected ghost assumption diagnostics'
fi
printf '%s\n' "$echo_core" >>"$logs/cores"
edit() {
    i=0
    while [ "$i" -lt "$3" ]; do
        file=$work/$1_$i.json
        "$erased" "$1" "$2.json" "$i" >"$file"
        printf '%s\n' "$file" >>"$logs/cores"
        i=$((i+1))
    done
}
edit invalid ghostarms 14
edit changed ghostmatch 8
"$erased" snapshot "$logs/cores" >"$logs/inputs"

src=$work/source
mkdir -p "$src/formal/lean/Makoto"
cp "$root/Cargo.toml" "$root/Cargo.lock" "$src/"
cp "$root/formal/lean/Makoto/Prelude.lean" "$root/formal/lean/Makoto/V2.lean" "$src/formal/lean/Makoto/"
tar -cf "$work/input.tar" --exclude .git --exclude target -C "$root" crates std
tar -xf "$work/input.tar" -C "$src"
rm "$work/input.tar"
examples=$src/crates/ukehi/examples
mkdir -p "$examples"
cp "$here/data_erased.rs" "$examples/data_erased.rs"
"$erased" rust "$here/data_goal.rs" >"$examples/erased_printer.inc"

core_path() {
    case "$1" in
        echo) printf '%s\n' "$echo_core" ;;
        *) printf '%s/%s.json\n' "$work" "$1" ;;
    esac
}
(
    cd "$src"
    export CARGO_TARGET_DIR="$src/target"
    while read -r input slots; do
        file=$(core_path "$input")
        # Only unsigned slot lists emitted by the checker are split.
        # shellcheck disable=SC2086
        cargo run -q --locked --offline -j "$jobs" -p ukehi --example data_erased -- "$file" $slots </dev/null
    done <"$logs/slots"
) >"$logs/production"

export LEAN_PATH="$work" LEAN_NUM_THREADS=1
while read -r probe inputs; do
    set --
    for input in $inputs; do
        case "$input" in
            invalid|changed)
                count=14
                if [ "$input" = changed ]; then count=8; fi
                i=0
                while [ "$i" -lt "$count" ]; do
                    set -- "$@" "$work/${input}_$i.json"
                    i=$((i+1))
                done ;;
            *) set -- "$@" "$(core_path "$input")" ;;
        esac
    done
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$here/$probe.lean" "$@" \
        </dev/null >"$logs/$probe" 2>&1 || { tail -c 3500 "$logs/$probe" >&2; exit 1; }
done <"$logs/probes"
"$erased" check "$logs" >"$logs/results"
"$erased" snapshot "$logs/cores" >"$logs/outputs"
cmp "$logs/inputs" "$logs/outputs" || fail 'changed Core bytes'
cat "$logs/results"

# Use one compiler pair for all release and verify operations. The probes
# run after the release subshell restores the pinned Lean toolchain.
receipt_table() {
    name=$1
    dir=$work/release-$name
    target=$dir/target/release
    output=$work/$name-receipts
    mkdir -p "$dir/src"
    cp "$work/$name/src/main.mkt" "$dir/src/main.mkt"
    "$erased" release "$name" >"$dir/Kamotsu.toml"
    printf '%s\n' "$dir/src/main.mkt" "$dir/Kamotsu.toml" >"$logs/package"
    "$erased" snapshot "$logs/package" >"$logs/before"
    release_step prove --native-proofs
    release_step build --release --native-proofs --locked --unreviewed
    release_step verify "$target/$name.ofuda" "$target/$name" --unreviewed
    mkdir "$output"
    "$erased" receipts "$work/$name.json" "$target/$name.ofuda" "$target/$name.evidence" "$output" >"$logs/$name-counts"
    release_snapshot >"$logs/$name-release"
    release_step build --release --native-proofs --locked --unreviewed
    release_snapshot >"$logs/$name-locked"
    cmp "$logs/$name-release" "$logs/$name-locked" || fail "locked release changed for $name"
}
release_step() {
    "$KAMOTSU" --package "$dir" "$@" </dev/null
    "$erased" snapshot "$logs/package" >"$logs/after"
    cmp "$logs/before" "$logs/after" || fail "changed release source for $name"
}
release_snapshot() {
    {
        printf '%s\n' "$dir/Kamotsu.lock" "$target/$name" "$target/$name.ofuda"
        find "$target/$name.evidence" -type f -print
    } >"$logs/release-files"
    "$erased" snapshot "$logs/release-files"
}
if [ "$releases" = yes ]; then
    "$erased" plan releases >"$logs/releases"
    (
        clean=''
        rest=$PATH:
        while [ -n "$rest" ]; do
            part=${rest%%:*}
            rest=${rest#*:}
            if [ -n "$part" ] && [ ! -x "$part/lean" ] && [ ! -x "$part/elan" ]; then
                clean=${clean:+$clean:}$part
            fi
        done
        [ -n "$clean" ] || fail 'no release tools on PATH'
        export PATH="$clean"
        while IFS= read -r item; do receipt_table "$item"; done <"$logs/releases"
    )
    "$erased" snapshot "$logs/tools" >"$logs/tools-after"
    cmp "$logs/tools-before" "$logs/tools-after" || fail 'changed release tools'
    set --
    while IFS= read -r item; do set -- "$@" "$work/$item-receipts"; done <"$logs/releases"
    [ "$#" -eq 11 ] || fail 'incomplete receipt list'
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$here/DataErasedReceiptsProbe.lean" \
        "$1" "$2" "$3" "$4" "$5" "$6" "$7" </dev/null >"$logs/receipts" 2>&1 ||
        { tail -c 3500 "$logs/receipts" >&2; exit 1; }
    shift 7
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$here/DataErasedSourceProofProbe.lean" \
        "$@" </dev/null >>"$logs/receipts" 2>&1 || { tail -c 3500 "$logs/receipts" >&2; exit 1; }
    "$erased" release-logs "$logs/receipts"
fi
