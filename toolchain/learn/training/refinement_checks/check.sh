#!/bin/sh
# Supplement compare_command/command_check.sh with JSON and publication checks.
# Contract comparisons run in full. For refinement refusals the earlier
# successful publications are restored byte for byte from the same recording.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: check.sh SEED KAMOTSU [contracts|refine ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
if [ "$#" = 0 ]; then set -- contracts refine; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
archive=$here/../../compare_command
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-refinement.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/cache" "$tmp/work" "$tmp/build"
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/build"
export OPTIMIZE=${OPTIMIZE:--O0} ELAN_HOME="$tmp/no-elan" KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../../.."
sh toolchain/build-tool.sh "$seed" "$here/main.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/learn/training/ltrain_messages
cd "$tmp"
work=$tmp/work

fail() {
    echo "$group run $at failed during $1" >&2
    tail -3 errors >&2
    tail -2 messages | cut -c1-350 >&2
    exit 1
}
perform() {
    at=$1
    status=$(cat "$group/$at.status")
    if [ "$group" = refine ] && [ "$status" = 0 ]; then return; fi
    pkg=$work/$(cat "$group/$at.in")
    set --
    dest=
    last=
    while IFS= read -r word; do
        case $word in @W/*) word=$work${word#@W} ;; esac
        if [ "$last" = --out ]; then dest=$word; fi
        set -- "$@" "$word"
        last=$word
    done < "$group/$at.args"
    if [ "$status" = 1 ]; then cp -R "$work" before; fi
    code=0
    "$driver" --message-format json --package "$pkg" "$@" >messages 2>errors </dev/null || code=$?
    [ "$code" = "$status" ] || fail "status $code"
    case $status in
        0) ./check proved messages "${dest:-$pkg}/learn.json" || fail proof ;;
        1)
            mode=refused
            if [ "$group" = refine ] && [ "$at" = 98 ]; then mode=counterexample; fi
            ./check "$mode" messages "$group/$at.err" || fail diagnostic
            if [ -n "$dest" ]; then
                [ ! -e "$dest" ] && [ ! -L "$dest" ] || fail publication
                unpublished=$((unpublished+1))
            fi
            diff -r before "$work" || fail 'fixture preservation'
            rm -r before
            refused=$((refused+1)) ;;
        *) fail 'recorded status' ;;
    esac
    runs=$((runs+1))
}

for group do
    case $group in
        contracts) expected='20 10 9' ;;
        refine) expected='77 77 60' ;;
        *) echo "unknown group $group" >&2; exit 2 ;;
    esac
    runs=0 refused=0 unpublished=0
    mkdir "$group"
    awk -v dir="$group" -f "$archive/recorded.awk" "$archive/recorded/$group.txt"
    rm -r "$work"; mkdir "$work"
    while read -r key first path; do
        case $key in
            clear) rm -r "$work"; mkdir "$work" ;;
            run) perform "$first" ;;
            put|keep)
                case $first in =*) file=$work/${first#=} ;; *) file=$group/$first ;; esac
                if [ "$key" = keep ] && [ "$group" = contracts ]; then
                    cmp "$file" "$work/$path" || fail "$path"
                else
                    mkdir -p "$work/$(dirname "$path")"
                    cp "$file" "$work/$path"
                fi ;;
            none) ;;
            *) echo "unsupported recording entry $key" >&2; exit 1 ;;
        esac
    done < "$group/plan"
    [ "$runs $refused $unpublished" = "$expected" ] || fail counts
    echo "$group passed $runs JSON checks including $refused refusals and $unpublished absent destinations"
done
