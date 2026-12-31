#!/bin/sh
# Filesystem controls for the original tempfile/conformance probe.
set -eu
umask 077
probe=$1
model=$2
root=$3
mkdir "$root"

check_publication() {
    [ "$(find "$dir" -print | wc -l)" -eq 2 ]
    [ "$(find "$dest" -type f -perm 0600 -print)" = "$dest" ]
    "$model" "$1" > "$root/expected"
    [ "$(wc -c < "$root/expected")" -eq "$1" ]
    cmp "$root/expected" "$dest"
}
for n in 0 1 257 65536 16777216 16801224 33554432; do
    dir=$root/new-$n
    mkdir "$dir"
    dest=$dir/published
    "$probe" "$dir/.pending" "$dest" "$n"
    check_publication "$n"
done
printf 'previous-original' > "$root/sentinel"
for kind in existing stale protected-destination protected-stage stage-directory destination-directory missing-parent oversize same-name; do
    dir=$root/$kind
    mkdir "$dir"
    stage=$dir/.pending
    dest=$dir/published
    n=301
    case "$kind" in
        existing) cp "$root/sentinel" "$dest" ;;
        stale) cp "$root/sentinel" "$stage" ;;
        protected-destination) cp "$root/sentinel" "$dir/old"; ln -s old "$dest" ;;
        protected-stage) cp "$root/sentinel" "$dir/old"; ln -s old "$stage" ;;
        stage-directory) mkdir "$stage" ;;
        destination-directory) mkdir "$dest" ;;
        missing-parent) dest=$dir/absent/published ;;
        oversize) n=33554433 ;;
        same-name) dest=$stage; n=123 ;;
    esac
    find "$dir" -print | sort > "$root/before"
    if "$probe" "$stage" "$dest" "$n"; then
        echo "Unexpected tempfile acceptance for $kind" >&2
        exit 1
    else
        [ "$?" = 1 ]
    fi
    find "$dir" -print | sort > "$root/after"
    cmp "$root/before" "$root/after"
    case "$kind" in
        existing) cmp "$root/sentinel" "$dest" ;;
        stale) cmp "$root/sentinel" "$stage" ;;
        protected-destination) [ "$(readlink "$dest")" = old ]; cmp "$root/sentinel" "$dir/old" ;;
        protected-stage) [ "$(readlink "$stage")" = old ]; cmp "$root/sentinel" "$dir/old" ;;
        stage-directory) [ -d "$stage" ] ;;
        destination-directory) [ -d "$dest" ] ;;
    esac
done
dir=$root/race
mkdir "$dir"
dest=$dir/winner
pids=
for id in 1 2 3 4 5 6 7 8; do
    "$probe" "$dir/staging-$id" "$dest" 131073 &
    pids="$pids $!"
done
wins=0
refused=0
for pid in $pids; do
    if wait "$pid"; then
        wins=$((wins + 1))
    elif [ "$?" = 1 ]; then
        refused=$((refused + 1))
    fi
done
[ "$wins" -eq 1 ] && [ "$refused" -eq 7 ] || exit 1
check_publication 131073
