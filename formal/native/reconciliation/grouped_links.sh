#!/bin/sh
# usage: grouped_links.sh EVIDENCE chain|slices NEW-DIR
# Extract the grouped code from the two timed builds of one kind and require
# the same batch, fallback and callers in both. NEW-DIR/0 and NEW-DIR/1 are
# outputs of grouped_image.sh. Standard output has the two image digests.
# The environment names the tools of grouped_image.sh, VECTOR_CHECKS and
# SAIL_TRIALS.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: grouped_links.sh EVIDENCE chain|slices NEW-DIR' >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
[ "$#" = 3 ] || usage
evidence=$1 kind=$2 out=$3
case $kind in
    chain) set -- a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f \
        217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7 ;;
    slices) set -- 9b808576fdf646407b44747875b3a770f9e833104028affa96c188eeabb7e909 \
        20d2a17753f4820c326f1b18a1c51026e9a7964ad5d0af2e489030e31fba0864 ;;
    *) usage ;;
esac
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
finished=
trap 'status=$?; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
mkdir "$out"
ask_dir=$out
. "$here/ask_checker.sh"
i=0
for suffix in '' -rebuild; do
    link=$evidence/niuepay-vector$suffix/$kind/measure
    { [ -f "$link" ] && [ ! -L "$link" ] && [ "$(wc -c <"$link")" -le 1048576 ]; } || fail 'invalid measured link'
    sh "$here/grouped_image.sh" "$link" "$kind" "$out/$i"
    [ "$(digest "$out/$i/image")" = "$1" ] || fail 'wrong Sail trial link'
    shift
    i=$((i+1))
done
cmp -s "$out/0/code" "$out/1/code" || fail 'different batch or fallback on rebuild'
if [ "$kind" = chain ]; then
    # Every caller word and its address, including the failure edges.
    for i in 0 1; do
        ask_checker "$VECTOR_CHECKS" caller-plan "$out/$i/image" >"$out/$i/plan"
        ask_checker "$SAIL_TRIALS" program 0 caller "$out/$i/plan" "$out/$i/image" >"$out/$i/caller"
    done
    cmp -s "$out/0/caller" "$out/1/caller" || fail 'different caller on rebuild'
fi
printf '["%s","%s"]\n' "$(digest "$out/0/image")" "$(digest "$out/1/image")"
finished=yes
