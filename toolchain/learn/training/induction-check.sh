#!/bin/sh
# Check the induction budgets, then add previously unseen examples.
# A focused driver can use TRAINING_VERIFY=.../bin/kamotsu for package replay.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: induction-check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
verify=$(absolute "${TRAINING_VERIFY:-$2}")
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-induction.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/publish"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/ltrain_induction_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/ltrain_messages"
cd "$tmp"
tar -xzf "$here/../wide_command/recorded.tar.gz"
fail() {
    echo "induction case $name failed" >&2
    tail -5 errors | cut -c1-400 >&2
    tail -3 events | cut -c1-400 >&2
    exit 1
}
set -f
if [ "$#" = 0 ]; then set -- bit-values not-distinct guided opaque interval feedback three-feedback three-bit pair8 pair64; fi
tab=$(printf '\t')
for name do
    case "$name" in
        bit-values|not-distinct) file=words ;;
        pair8|pair64|guided|feedback|three-feedback|three-bit|opaque|interval) file=asserted ;;
        *) echo "unknown induction case $name" >&2; exit 2 ;;
    esac
    grep "^$name$tab" "recorded/$file.txt" >request
    [ "$(wc -l <request)" -eq 1 ]
    IFS="$tab" read -r label package options reason <request
    original=$tmp/recorded/packages/$package
    input=$tmp/input-$name
    cp -R "$original" "$input"
    # Expand placeholder names separately so the file path can contain blanks.
    case "$name" in
        bit-values) values=two ;;
        not-distinct) values=twice ;;
        opaque) values=values ;;
        *) values= ;;
    esac
    # shellcheck disable=SC2086
    set -- ${options% --probe-values *}
    if [ -n "$values" ]; then set -- "$@" --probe-values "$tmp/recorded/$values.json"; fi
    out=$tmp/publish/$name
    rc=0
    (cd "$input" && "$driver" --package "$input" --message-format json learn "$@" --out "$out") >events 2>errors || rc=$?
    diff -r "$original" "$input"
    if [ "$file" = words ]; then
        [ "$rc" != 0 ] && [ ! -e "$out" ] && [ ! -L "$out" ] || fail
        grep -F -- "${reason%;*}" errors events | grep -Fq -- "${reason#*;}" || fail
        if grep -Fq '"kind":"learn"' events; then fail; fi
        echo "$name refused as expected"
        continue
    fi
    [ "$rc" = 0 ] || fail
    cmp "$input/Kamotsu.toml" "$out/Kamotsu.toml"
    cmp "$input/src/tone.spec.mkt" "$out/src/tone.spec.mkt"
    ./check "$name" events "$out/learn.json" "recorded/asserted/$name.json" || fail
    sed -n "s/^$name$tab//p" recorded/examples.txt > unseen
    case "$name" in
        pair8|pair64) count=1 ;;
        three-*) count=12 ;;
        *) count=4 ;;
    esac
    [ "$(grep -c '^example preview(' unseen)" -eq "$count" ] || fail
    cat unseen >> "$out/src/tone.spec.mkt"
    "$verify" --package "$out" test > tests 2>&1 || { cat tests >&2; exit 1; }
    echo "$name passed ($count unseen examples)"
done
