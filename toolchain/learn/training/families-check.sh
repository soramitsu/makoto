#!/bin/sh
# Check dispatch to tree, graph and wide learners through the training loop.
# A focused driver can use TRAINING_VERIFY=.../bin/kamotsu for package replay.
set -eu
[ "$#" = 2 ] || { echo 'usage: families-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
verify=$(absolute "${TRAINING_VERIFY:-$2}")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-families.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/publish"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/ltrain_families_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/ltrain_messages"
cd "$tmp"
sh "$here/../structured_command/packages.sh" "$tmp/fixtures"
tar -xzf "$here/../wide_command/recorded.tar.gz"
structured="$here/../structured_command/cases"
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
fail() { echo "training route $name failed" >&2; tail -4 events errors | cut -c1-500 >&2; exit 1; }
run() {
    rc=0
    (cd "$input" && "$driver" --package "$input" --message-format json learn "$@" --out "$tmp/publish/model") > events 2> errors || rc=$?
    diff -r "$input" "$original"
}
reject() {
    [ "$rc" = 1 ] && ./check refused events "$1" || fail
    empty
    echo "$name refused as expected"
}
empty() {
    [ -d publish ] && [ ! -L publish ] || fail
    find publish -mindepth 1 -print >leftovers
    [ ! -s leftovers ] || fail
}
reload() {
    cmp "$input/Kamotsu.toml" publish/model/Kamotsu.toml
    cmp "$input/src/$module.spec.mkt" "publish/model/src/$module.spec.mkt"
    mv publish/model/learn.json "$name.json"
}
replay() {
    "$verify" --package "$tmp/publish/model" test >tests || { cat tests >&2; exit 1; }
    mv publish/model "$name"
    echo "$name passed"
}
set -f
# Several models have a shorter alternative. Static selection must still
# choose the plain source, with its own obligation count and step totals.
for name in fold-static out-at hf-narrow fold-samples gr-one gr-two pick feat feat-bad0 feat-bad1 feat-bad2 feat-bad3 \
    fold-wide out-bad0 out-bad1 out-bad2 bad-length sh-fold2 sh-gnn sh-hops sh-width; do
    grep "^$name|" "$structured/requests.txt" >request
    [ "$(wc -l <request)" -eq 1 ]
    IFS='|' read -r label package rank options <request
    original=$tmp/fixtures/$package
    input=$tmp/source-$name
    cp -R "$original" "$input"
    "$verify" --package "$input" --message-format json check >before
    # The recorded arguments have no spaces.
    # shellcheck disable=SC2086
    run $options
    if [ "$rank" = - ]; then
        reject "$(sed -n "s/^$name refused //p" "$structured/recorded.txt")"
        continue
    fi
    [ "$rc" = 0 ] || fail
    grep "^$name plain " "$structured/recorded.txt" >result
    read -r label form digest count validation <result
    printf '%s\n' "$validation" >validation.json
    item=$(printf '%s\n' "$options" | sed 's/.*--item \([^ ]*\).*/\1/')
    target=$(printf '%s\n' "$options" | sed 's/.*--as \([^ ]*\).*/\1/')
    module=${target%%::*}
    [ "$(hash "publish/model/src/$module.mkt")" = "$digest" ] || fail
    reload
    "$verify" --package "$tmp/publish/model" --message-format json check >after
    ./check "$name" "$name.json" validation.json "$count" "$item" "$target" before after || fail
    replay
done
module=tone
original=$tmp/recorded/packages/reading
input=$tmp/reading
cp -R "$original" "$input"
set -- --item tone::exact --as tone::preview --max-error 0
name=unsampled
run "$@" --architecture bit-tree --selection static
[ "$rc" = 2 ] && head -1 errors | grep -F 'error[K0001]' | grep -Fq -- '--samples' || fail
empty
set -- "$@" --samples 512
name=native
run "$@" --selection native
reject 'native'
name=override
run "$@" --architecture tree
reject '16 input'
name=exhaustive
run "$@" --induce --counterexamples exhaustive
reject '16 input bits'
for name in bt auto-default auto-named discover repr memory induce ranked; do
    panel=$name
    if [ "$name" = ranked ]; then panel=induce; fi
    awk -F '\t' -v name="$panel" '$1 == name && $2 == "reading" {print $3; n++} END {exit n != 1}' recorded/runs.txt >request
    read -r options <request
    if [ "$name" = ranked ]; then options="$options --ranking learned"; fi
    # shellcheck disable=SC2086
    run $options
    [ "$rc" = 0 ] || fail
    ./check "$name" publish/model/learn.json "recorded/reports/$panel.validation" induce.json || fail
    sed -n '/^pub fn preview/,$p' publish/model/src/tone.mkt >preview
    grep -Fq 'r.signal.level' preview || fail
    if grep -Fq 'exact(' preview; then fail; fi
    reload
    replay
done
