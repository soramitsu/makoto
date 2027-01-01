#!/bin/sh
# Check the nonempty entry against the archived loop program and six receipts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
pkg=$(CDPATH='' cd -- "$here/../../../native/s1_scalar" && pwd)
fail() { echo "$*" >&2; exit 2; }
bundle='' report='' check='' objects='' prior='' compiler='' jobs=2
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help)
            echo 'Usage: sh corevc_entry.sh --bundle PATH (--report NEW | --check-report FILE)'
            echo '       [--jobs 1|2] [--kamotsu PINNED_BINARY]'
            echo '       [--trusted-objects DIRECTORY --identity-report FILE]'
            exit 0;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --bundle) bundle=$2;;
        --report) report=$2;;
        --check-report) check=$2;;
        --trusted-objects) objects=$2;;
        --identity-report) prior=$2;;
        --kamotsu) compiler=$2;;
        --jobs) jobs=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$bundle" ] || fail '--bundle is required'
[ -n "$report$check" ] || fail 'choose --report or --check-report'
[ -z "$report" ] || [ -z "$check" ] || fail 'conflicting report options'
case "$jobs" in 1|2) ;; *) fail 'expected one or two jobs';; esac
if [ -n "$objects$prior" ]; then
    [ -n "$objects" ] && [ -n "$prior" ] && [ -n "$report" ] ||
        fail 'supply both --trusted-objects and --identity-report with --report'
fi
bundle=$(CDPATH='' cd -- "$bundle" && pwd -P)
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
job=$(CDPATH='' cd -- "$job" && pwd -P)
tree=$job/parents
entry=$job/entry
mkdir "$entry"
if [ -z "${S1_SCALAR:-}" ]; then S1_SCALAR=$(sh "$here/service_build.sh" s1_scalar "$job"); fi
export S1_SCALAR
release=$bundle/s1/loop/locked/target/release
"$S1_SCALAR" entry "$pkg/templates" "$here/entry_loop" "$release/arith.ofuda" "$job" >"$entry/CoreVCEntryObserved.lean"
modules='CoreVCEntry CoreVCEntryTable CoreVCEntryRelease CoreVCEntryObserved CoreVCEntryExample'
for name in $modules CoreVCEntryExercise; do
    if [ "$name" != CoreVCEntryObserved ]; then cp "$here/$name.lean" "$entry/"; fi
done

if [ -n "$compiler" ]; then
    # The self-hosted compiler starts the programs in libexec/makoto beside its
    # own directory. A recorded older compiler has none.
    from=$(CDPATH='' cd -- "$(dirname -- "$compiler")/.." && pwd -P)
    mkdir -p "$job/frozen/bin"
    cp "$compiler" "$job/frozen/bin/kamotsu"
    chmod 500 "$job/frozen/bin/kamotsu"
    if [ -d "$from/libexec/makoto" ]; then
        mkdir "$job/frozen/libexec"
        cp -R "$from/libexec/makoto" "$job/frozen/libexec/"
        cp "$from/bin/makotoc" "$job/frozen/bin/"
    fi
    "$S1_SCALAR" compiler "$job/frozen/bin/kamotsu"
    for mode in ordinary locked; do
        dir=$job/$mode
        mkdir "$dir" "$dir/src"
        cp "$here/fixture/Kamotsu.toml" "$dir/"
        cp "$job/main.mkt" "$dir/src/"
        : >"$dir/src/main.spec.mkt"
        set -- build --release --unreviewed
        if [ "$mode" = locked ]; then
            cp "$job/ordinary/Kamotsu.lock" "$dir/"
            set -- "$@" --locked
        fi
        (
            cd "$dir"
            export PATH="$job/empty" ELAN_HOME="$job/absent" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1
            "$job/frozen/bin/kamotsu" "$@"
            "$job/frozen/bin/kamotsu" verify --unreviewed target/release/arith.ofuda target/release/arith
        )
        cmp "$dir/target/release/arith.ofuda" "$job/arith.ofuda"
        diff -qr "$release/arith.evidence" "$dir/target/release/arith.evidence"
    done
    cmp "$job/ordinary/Kamotsu.lock" "$job/locked/Kamotsu.lock"
    diff -qr "$job/ordinary/target/release" "$job/locked/target/release"
    "$S1_SCALAR" compiler "$job/frozen/bin/kamotsu"
    echo 'Matched both generated releases and the six archived payloads.'
fi

scalar() {
    sh "$here/corevc_scalar.sh" identity --bundle "$bundle" --jobs "$jobs" "$@"
}
if [ -n "$check" ]; then
    "$S1_SCALAR" entry-validate "$entry" "$check" "$job/inputs.json" >"$job/identity.json"
    scalar --check-report "$job/identity.json"
    echo 'Matched entry fixture, proof sources and pinned parent audit without Lean.'
    exit 0
fi
case "$(lean --version)" in "Lean (version 4.30.0,"*) ;; *) fail 'expected Lean 4.30.0';; esac
if [ -z "${S1_ARCHIVE:-}" ]; then S1_ARCHIVE=$(sh "$here/service_build.sh" s1_archive "$job"); fi
export S1_ARCHIVE
if [ -n "$objects" ]; then
    objects=$(CDPATH='' cd -- "$objects" && pwd -P)
    cp "$prior" "$job/identity.json"
    scalar --tree "$tree" --check-report "$job/identity.json"
    # The interpreter exercises run outside the proof import graph.
    (cd "$tree" && find shared loop -type f -name '*.lean') >"$job/files"
    total=0
    while IFS= read -r file; do
        case "${file##*/}" in
            CoreVCNativeExercise.lean|CoreVCNativeAutoExercise.lean|CoreVCNativeReleaseExercise.lean|CoreVCNativeIdentityExercise.lean) continue;;
        esac
        cmp "$tree/$file" "$objects/$file"
        artifact=${file%.lean}.olean
        cp "$objects/$artifact" "$tree/$artifact"
        total=$((total+1))
    done <"$job/files"
    [ "$total" = 212 ] || fail 'different dependency count'
    echo 'Trusting 212 source-matched objects from the prior replay.'
else
    scalar --tree "$tree" --report "$job/identity.json"
fi
dir=$tree/loop
for name in $modules; do
    cp "$entry/$name.lean" "$dir/"
    echo "Checking loop $name"
    if ! sh "$pkg/../s1_archive/replay.sh" "$tree" loop "$name" >"$dir/$name.log" 2>&1; then
        tail -c 2000 "$dir/$name.log" >&2
        exit 1
    fi
done
cp "$entry/CoreVCEntryExercise.lean" "$dir/"
(
    cd "$dir"
    export LEAN_PATH="$dir:$tree/shared" LEAN_NUM_THREADS=1
    run() { lean -j1 -s131072 -M6500 -DwarningAsError=true "$@"; }
    run --stdin <"$pkg/audits/entry.lean.in" >entry.audit 2>&1 || { cat entry.audit >&2; exit 1; }
    run --run CoreVCEntryExercise.lean >entry.result 2>&1 || { cat entry.result >&2; exit 1; }
    cat entry.audit entry.result
)
"$S1_SCALAR" entry-append "$dir" "$job/identity.json" "$job/inputs.json" >"$job/report"
"$S1_ARCHIVE" publish "$job/report" "$report"
