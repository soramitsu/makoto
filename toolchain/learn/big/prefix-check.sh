#!/bin/sh
# Check the review pin, complete observation prefix and early refusals
# against the installed package command.
set -eu
[ "$#" = 2 ] || { echo 'usage: prefix-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-prefix.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work" "$tmp/objective"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/command_prefix.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/learn/training/ltrain_messages
original=$PWD/examples/learn-minimize
cp -R "$original/Kamotsu.toml" "$original/src" "$tmp/objective/"
cp -R "$here/../minimize_command/tests/packages/big" "$tmp/big"
cd "$tmp"
search() {
    want=$1
    name=$2
    shift 2
    status=0
    "$driver" --package "$package" --message-format json learn --minimize --item "$item" "$@" > "$name" 2> err || status=$?
    if [ "$status" != "$want" ]; then tail -3 "$name" err >&2; exit 1; fi
    for path in Kamotsu.lock learn.json target/learn; do
        [ ! -e "$package/$path" ] && [ ! -L "$package/$path" ] || exit 1
    done
}
reject() {
    expected=$1
    shift
    search "$expected" refused "$@"
    if grep -Fq '"kind":"learn"' refused; then exit 1; fi
    case "$expected" in
        1) grep -Fq '"code":"K0603"' refused ;;
        2) grep -Fq 'error[K0001]' err ;;
    esac
}
reject_save() {
    reject 1 "$@" --save unexpected.json
    [ ! -e unexpected.json ] && [ ! -L unexpected.json ] || exit 1
}
package=objective
item=calibration::level
search 0 full --at-most 0
review=$(sed -n 's/^{"kind":"learn".*"review_digest":"\(sha256:[0-9a-f]\{64\}\)".*/\1/p' full)
test "${#review}" = 71
search 1 miss --at-most 0 --probes 3 --expect-review "$review"
search 0 four --at-most 0 --probes 4
search 1 three --at-most 0 --probes 3
grep -F '"kind":"learn"' miss > pinned
grep -F '"kind":"learn"' three > unpinned
cmp pinned unpinned
for other in 0 -1 245003304183075693693629717350873112248; do
    printf '[["245003304183075693693629717350873112248"],["%s"]]' "$other" > rows.json
    if [ "$other" = 0 ]; then
        search 0 pool --at-most 0 --probes 1 --inputs "$tmp/rows.json"
        # A linked pool must fail even when its target just passed.
        ln -s rows.json linked-rows.json
        reject_save --at-most 0 --probes 1 --inputs linked-rows.json
        grep -Fq 'cannot read linked-rows.json' refused
        rm linked-rows.json
    else
        search 1 invalid --at-most 0 --probes 1 --inputs "$tmp/rows.json"
        grep -Fq '"code":"K0603"' invalid
        if grep -Fq '"kind":"learn"' invalid; then exit 1; fi
    fi
done
./check full four miss pool
cmp "$original/Kamotsu.toml" objective/Kamotsu.toml
diff -r "$original/src" objective/src
echo 'Review pin, four costs, three-query prefix and complete pool checks passed'
package=big
item=calibration::units
reject 1 --at-most -1
reject 2 --at-most 3.5
reject 2 --at-most 1_000
for bounds in '[[-1, 2]]' '[["-1", null]]' '[["1.5", "2"]]' '[[1.0, 2]]' '[[2, 1]]'; do
    reject 1 --bounds "$bounds"
done
echo 'Invalid integer thresholds and domains refused'

# Resume resolves an explicit link to the history. The original bytes
# must survive both a read-only resume and each refused request.
package=bigint
item=cost::loss
cp -R "$here/../minimize_command/tests/packages/bigint" "$package"
search 0 first --probes 6 --save good.json
cp good.json original.json
ln -s good.json linked-save.json
search 0 resumed --probes 2 --resume linked-save.json
grep -Fq '"resumed":{"observations":6,"outside_domain":0,"rechecks":1}' resumed
test -L linked-save.json
cmp original.json good.json
sed 's/"makoto.learn.observations.v1"/"v0"/' good.json > run.json
grep -Fq '"v0"' run.json
sed 's/"schema":/"schema":"makoto.learn.observations.v1","schema":/' good.json > duplicate.json
grep -Fq '"schema":"makoto.learn.observations.v1","schema":' duplicate.json
reject_save --probes 2 --resume duplicate.json
for saved in run.json missing.json; do
    reject 1 --probes 2 --resume "$saved"
    case "$saved" in
        run.json) grep -Fq 'expected the schema' refused ;;
        missing.json) grep -Fq 'cannot read missing.json' refused ;;
    esac
done
cmp original.json good.json
diff -r "$here/../minimize_command/tests/packages/bigint" "$package"
echo 'Linked history resumed. Linked rows, duplicate fields, missing and obsolete histories refused.'
