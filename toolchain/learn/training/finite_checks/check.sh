#!/bin/sh
# Replay five trained sequences without their inputs, then reject one
# changed fact in each proof. Usage: check.sh SEED KAMOTSU [CASE ...]
set -eu
[ "$#" -ge 2 ] || { echo 'usage: check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
if [ "$#" = 0 ]; then set -- sequence stream stop function predicate; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-finite.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work" "$tmp/cache"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../../.."
sh toolchain/build-tool.sh "$seed" "$here/main.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/learn/minimize_command/lmin_json \
    toolchain/learn/training/ltrain_messages
root=$(pwd -P)
cd "$tmp"

fail() {
    echo "$name failed during $1" >&2
    tail -3 log >&2
    tail -2 "$2" | cut -c1-350 >&2
    exit 1
}

for name do
    input=$tmp/$name-input
    out=$tmp/$name-output
    scope=all
    case "$name" in
        sequence) shape=switch; scope=$input/domain.json ;;
        stream) shape=graph ;;
        stop|function) shape=tree ;;
        predicate) shape=graph; scope=all-success ;;
        *) echo "unknown case $name" >&2; exit 2 ;;
    esac
    case "$shape" in
        switch) item=handoff::play; target=handoff::preview; width=1 ;;
        graph) item=flow::incoming; target=flow::amounts; width=1 ;;
        tree) item=tree::labels; target=tree::both; width=2 ;;
    esac
    if [ "$shape" = tree ]; then set -- --architecture fold
    else set -- --architecture gnn --hops 1; fi

    source=$root/examples/learn-$name-$shape
    mkdir "$input"
    cp -R "$source/src" "$source/Kamotsu.toml" "$source/inputs.json" "$source/domain.json" "$input/"
    "$driver" --package "$input" --message-format json learn --item "$item" --as "$target" \
        --selection static --output-length "$name" --hidden-width "$width" --max-error 0 \
        --inputs "$input/inputs.json" --prove-equivalent "$scope" "$@" --out "$out" \
        >published 2>log || fail publication published
    [ ! -e "$input/learn.json" ] && [ ! -L "$input/learn.json" ] || fail isolation published
    [ -f "$out/learn.json" ] && [ ! -L "$out/learn.json" ] || fail report published
    rm -r "$input"

    "$driver" --package "$out" --message-format json learn --check-equivalence >replay 2>log || fail replay replay
    ./check "$name" published "$out/learn.json" replay >changed || fail validation published
    mv changed "$out/learn.json"
    code=0
    "$driver" --package "$out" --message-format json learn --check-equivalence >refusal 2>log || code=$?
    [ "$code" = 1 ] && ./check refused refusal || fail mutation refusal
    echo "$name passed"
done
