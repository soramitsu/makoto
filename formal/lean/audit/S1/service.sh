#!/bin/sh
# Replay a reviewed Windows service audit in a fresh proof tree.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
die() { echo "$*" >&2; exit 1; }
usage() {
    cat <<'HELP'
Usage: sh service.sh AUDIT --work NEW_DIR [--inputs DIR --reviewed DIR] PARENTS
  echo_lock          --checked DIR
  echo_shared        --lock DIR --checked DIR
  echo_frames        --shared DIR --host DIR
  echo_atomic        --shared DIR
  echo_pending       --atomic DIR
  echo_record        --lock DIR --consumer DIR
  host_parent        --host DIR --checked DIR (no inputs or reviewed archive)
  host_tasks         --depth DIR --atomic DIR
  host_conditions    --entry DIR --host DIR --provider DIR
  host_finite        --conditions DIR --checked DIR --heap DIR --provider DIR --escape FILE
  gate_depth         --bundle DIR --finite DIR
  gate_entry         --parent DIR --host DIR --checked DIR
  gate_bundle        --entry DIR --checked DIR --archive DIR --provider DIR
  stats_constructor  --checked DIR --inputs DIR [--archive DIR] [--names NAME ...]
                     [--reviewed DIR --provider DIR]
These audits use compiled fixtures or saved Core instead of --inputs and --reviewed.
  data_box_nested    --checked DIR --compiler MAKOTOC
  host_box           --checked DIR --host DIR --compiler MAKOTOC
  samples            --compiler MAKOTOC --names NAME ... (emit heap fixtures only)
  task_fork          --tasks DIR --atomic DIR
  stats_composed     --checked DIR
  stats_consumer     --checked DIR [--constructor-run DIR]
All parent directories must contain trusted Lean sources and compiled objects.
HELP
}
case ${1:-} in
    -h|--help) usage; exit 0;;
    '') usage >&2; exit 2;;
esac
audit=$1
shift
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$audit" = gate_entry ] && [ "$#" = 1 ] && [ "$1" = --sources ]; then
    sources=1
    shift
else
    sources=0
fi
while [ "$#" -gt 0 ]; do
    case $1 in
        --names)
            [ ! -e "$tmp/arg.names" ] || die "duplicate --names"
            shift
            while [ "$#" -gt 0 ]; do
                case $1 in --*) break;; ''|*[!A-Za-z0-9._-]*) die "invalid package name $1";; esac
                echo "$1" >> "$tmp/arg.names"
                shift
            done
            [ -s "$tmp/arg.names" ] || die 'missing --names values'
            continue;;
        --conditions|--heap|--escape|--archive|--work|--inputs|--reviewed|--provider|--checked|--lock|--shared|--atomic|--host|\
        --consumer|--depth|--entry|--parent|--bundle|--finite|--tasks|--compiler|--constructor-run) ;;
        -h|--help) usage; exit 0;;
        *) die "unknown service argument $1";;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || die "missing path for $1"
    key=${1#--}
    [ ! -e "$tmp/arg.$key" ] || die "duplicate service argument $1"
    case $2 in
        *'
'*) die "expected a single-line path";;
        /*) path=$2;;
        *) path=$PWD/$2;;
    esac
    printf '%s\n' "$path" > "$tmp/arg.$key"
    shift 2
done
need() {
    [ -s "$tmp/arg.$1" ] || die "missing --$1 for $audit"
    : > "$tmp/used.$1"
    cat "$tmp/arg.$1"
}
check_args() {
    for arg in "$tmp"/arg.*; do
        key=${arg##*.}
        [ -e "$tmp/used.$key" ] || die "unexpected --$key for $audit"
    done
}
if [ -n "${S1_SERVICE_DRIVER:-}" ]; then
    case $S1_SERVICE_DRIVER in
        /*) driver=$S1_SERVICE_DRIVER;;
        *) driver=$PWD/$S1_SERVICE_DRIVER;;
    esac
else
    "$here/service/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_service
fi
cd "$here"
if [ "$sources" = 1 ]; then
    "$driver" plan "$audit"
    exit 0
fi
work=$(need work)
. "$here/service/fixtures.sh"
. "$here/service/corpus.sh"
saved=
case $audit in
    stats_constructor|gate_bundle) corpus_args;;
    host_finite) finite_inputs;;
    data_box_nested|host_box|samples)
        compiler=$(need compiler)
        [ -x "$compiler" ] || die "missing compiler $compiler";;
    stats_consumer)
        if [ -s "$tmp/arg.constructor-run" ]; then saved=$(need constructor-run); fi;;
esac
if [ "$audit" = samples ]; then
    need names > "$tmp/samples"
    check_args
    mkdir "$work"
    while IFS= read -r name; do sample "$name" </dev/null; done < "$tmp/samples"
    exit 0
fi
"$driver" requests "$audit" > "$tmp/requests"
: > "$tmp/parents"
: > "$tmp/probes"
while read -r name probe; do
    if [ -z "$probe" ]; then
        need "$name" >> "$tmp/parents"
        continue
    fi
    echo "$name $probe" >> "$tmp/probes"
    case $name in box|boxmixed|mixedreserve|heapchecks|worker) continue;; esac
    case $audit in gate_bundle|host_finite) continue;; esac
    inputs=$(need inputs)
    reviewed_input "$name" "$inputs/$name.json" "$inputs/$name.ukehi"
done < "$tmp/requests"
check_args

"$driver" plan "$audit" > "$tmp/plan"
"$driver" audit "$audit" > "$tmp/audit.lean"
tree=$work/proof
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat ../../lean-toolchain)}
case $audit in
    stats_consumer|stats_composed|stats_constructor)
        if [ "$audit" = stats_constructor ]; then mkdir "$work"; else mkdir -p "$work"; fi
        version=$(sed 's,^leanprover/lean4:v,,' ../../lean-toolchain)
        case $(lean --version) in "Lean (version $version,"*) ;; *) die "expected Lean $version";; esac;;
    *) mkdir "$work";;
esac
case $audit in
    stats_constructor|gate_bundle) corpus_inputs;;
    host_finite) finite_rows;;
    data_box_nested) sample box;;
    task_fork) workers;;
    host_box) "$driver" host host_box > "$tmp/host";;
esac
mkdir "$tree"
count=0
parents=$tmp/parents
while read -r action name rel src digest; do
    dest=$tree/$rel
    dir=${dest%/*}
    [ -d "$dir" ] || mkdir -p "$dir"
    if [ "$name" = StatsConstructorPrinter ]; then
        "$driver" printer "$audit" > "$dest"
    else
        cp "$src" "$dest"
    fi
    printf '%s  %s\n' "$digest" "$rel" >> "$tmp/sources.sha256"
    if [ "$action" = prior ]; then
        obj=
        if [ "$audit" = host_box ]; then
            if grep -Fxq "$name" "$tmp/host"; then parents=$tmp/arg.host; else parents=$tmp/arg.checked; fi
        fi
        while IFS= read -r parent; do
            if [ -f "$parent/$rel" ]; then
                cmp -s "$dest" "$parent/$rel" || die "changed parent source $name"
                if [ -z "$obj" ]; then obj=$parent/${rel%.lean}.olean; fi
            fi
        done < "$parents"
        [ -n "$obj" ] || die "missing parent source $name"
        [ -f "$obj" ] || die "missing checked parent object $name"
        ln -s "$obj" "${dest%.lean}.olean"
        count=$((count+1))
    fi
done < "$tmp/plan"
if [ "$audit" = host_parent ]; then echo "Matched $count dependency sources."; fi
if [ "$audit" = host_box ]; then echo "Matched $count trusted dependency sources."; fi
export LEAN_PATH=$tree LEAN_NUM_THREADS=1
(
    cd "$tree"
    shasum -a 256 -c "$tmp/sources.sha256" > /dev/null
    while read -r action name rel src digest; do
        [ "$action" = build ] || continue
        echo "Checking $name"
        lean -j1 -s131072 -M6800 -DwarningAsError=true -o "${rel%.lean}.olean" "$rel" </dev/null
        leanchecker "$name" </dev/null
    done < "$tmp/plan"
    shasum -a 256 -c "$tmp/sources.sha256" > /dev/null
    if ! lean -j1 -s131072 -M6800 -DwarningAsError=true --stdin < "$tmp/audit.lean" > "$tmp/audited" 2>&1; then
        cat "$tmp/audited" >&2
        exit 1
    fi
)
case $audit in
    stats_consumer|stats_composed|stats_constructor)
        awk 'NR!=1 || !/^Audited / {exit 1} END {if (NR!=1) exit 1}' "$tmp/audited" || die 'assumption audit';;
    data_box_nested|host_box) prepare_core_stack;;
esac
cat "$tmp/audited"
case $audit in stats_constructor|gate_bundle) corpus_run;; esac
while read -r name probe; do
    case $name in
        box|boxmixed|mixedreserve|heapchecks)
            if [ "$name" != box ]; then sample "$name"; fi
            cp "$probe.lean" "$tree/$probe.lean"
            set -- "$probe.lean" "$work/$name.json"
            if [ "$name" = heapchecks ]; then set -- "$@" "$work/mixedreserve.json"; fi;;
        transfer)
            set -- "$here/$probe.lean" "$work/transfer"
            while IFS= read -r pkg; do set -- "$@" "$inputs/$pkg.json"; done < "$tmp/windows";;
        worker)
            set -- "$here/$probe.lean" "$work/Worker/core.json" "$work/Detached/core.json" \
                "$work/Wrong/core.json" "$work/Fallback/core.json" "$work/Allocate/core.json";;
        *) set -- "$here/$probe.lean" "$inputs/$name.json";;
    esac
    if ! (cd "$tree" && lean -j1 -s131072 -M6800 -DwarningAsError=true \
            --run "$@" </dev/null) > "$tmp/output" 2>&1; then
        cat "$tmp/output" >&2
        exit 1
    fi
    "$driver" probe "$audit" "$probe" "$tmp/output"
done < "$tmp/probes"
case $audit in stats_consumer|stats_composed) stats_report;; esac
