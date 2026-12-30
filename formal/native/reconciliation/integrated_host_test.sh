#!/bin/sh
# Check how the integrated drivers read their options. The options that each
# mode requires, their order and the messages come from the Python hosts.
# A small reader takes the place of the Makoto readers, so no archive or
# build is needed. It reports the first request that follows the options.
# usage: integrated_host_test.sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/integrated_host.XXXXXX")
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/readers" "$tmp/parent"
# The drivers read some pinned digests from the source tree before the
# options. Every other request ends the run.
cat >"$tmp/readers/stand_in" <<'READER'
#!/bin/sh
case ${0##*/}:${1:-}:${2:-} in
proof_archive:text:*/parent/*) ;;
proof_archive:text:*) printf '%064d\n' 0; exit 0 ;;
esac
echo 'options accepted' >&2
exit 1
READER
chmod +x "$tmp/readers/stand_in"
for package in "$here"/*/Kamotsu.toml; do
    package=${package%/Kamotsu.toml}
    ln -s stand_in "$tmp/readers/${package##*/}"
done

runs=0
# drive STATUS MESSAGE DRIVER ARGUMENT... compares the last line of errors.
drive() {
    status=$1
    message=$2
    driver=$3
    shift 3
    code=0
    PROOF_READERS=$tmp/readers sh "$here/$driver.sh" "$@" >"$tmp/out" 2>"$tmp/err" </dev/null || code=$?
    if [ "$code" != "$status" ] || [ "$(tail -n 1 "$tmp/err")" != "$message" ]; then
        echo "$driver $*" >&2
        echo "Expected exit $status with: $message" >&2
        echo "Received exit $code with: $(tail -n 1 "$tmp/err")" >&2
        exit 1
    fi
    runs=$((runs+1))
}
# command OMITTED sets the arguments of the mode without one option.
missing='the following arguments are required:'
modes=0
while IFS='|' read -r driver mode required other; do
    names=
    for name in $required; do names="$names, --$name"; done
    # An empty mode adds no argument.
    drive 2 "$driver.sh: error: $missing ${names#, }" "$driver" ${mode:+"$mode"}
    for omitted in $required ''; do
        set -- ${mode:+"$mode"}
        for name in $required $other; do
            [ "$name" = "$omitted" ] || set -- "$@" "--$name" "$tmp/parent"
        done
        set -- "$@" --archive "$tmp/parent"
        if [ -n "$omitted" ]; then
            drive 2 "$driver.sh: error: $missing --$omitted" "$driver" "$@"
        else
            drive 1 'options accepted' "$driver" "$@"
            drive 1 'options accepted' "$driver" "$@" "--${required%% *}=$tmp/parent"
        fi
    done
    modes=$((modes+1))
done <<'MODES'
effect_graph||packet arm inner|
effect_graph|--run-values|packet arm inner graph|
effect_graph|--run-ranges|packet arm inner values runtime|
effect_graph|--run-runtime|packet arm inner values|
effect_graph|--run-widths|packet arm inner values runtime|
effect_graph|--joint|packet arm effects inner|
effect_graph|--conversion|packet ranges|
effect_vector||packet arm root operands inner|
effect_vector|--run-predicate|packet arm root operands inner|vector
effect_vector|--run-remaining|packet arm root operands inner|vector
effect_vector|--run-trials|packet arm vector|
effect_vector|--run-search|inner packet arm|
integrated_build||packet arm|
integrated_build|--run-policy|packet arm|
integrated_build|--run-mops|packet arm inner values|
integrated_build|--trials|packet arm effects inner|
integrated_build|--policy-trials|packet arm effects inner|
integrated_float_trials||packet arm|
integrated_float_trials|--run-vectors|packet arm|
integrated_float_trials|--run-fixed|packet arm concrete|
integrated_float_trials|--run-decoder|packet arm effects|
integrated_proof||packet arm effects|
integrated_proof|--run-memory|packet arm|effects
integrated_proof|--run-scalars|packet arm effects integrated|
integrated_proof|--run-a32|packet arm root operands inner|
MODES
[ "$modes" = 25 ]

# Options without a value, at the end of a complete command. The other
# drivers have none.
base="--packet $tmp/parent --arm $tmp/parent --archive $tmp/parent"
# The temporary folder has no spaces.
# shellcheck disable=SC2086
{
    drive 1 'options accepted' integrated_build --run-policy $base --constraints
    drive 1 'options accepted' effect_vector $base --vector "$tmp/parent" --run-trials
    drive 1 'options accepted' effect_vector $base --inner "$tmp/parent" --run-search
    for mode in predicate remaining; do
        drive 1 'options accepted' effect_vector $base --root "$tmp/parent" --operands "$tmp/parent" \
            --inner "$tmp/parent" --vector "$tmp/parent" "--run-$mode"
    done
    vector='use --vector with --run-predicate or --run-remaining'
    set -- $base --root "$tmp/parent" --operands "$tmp/parent" --inner "$tmp/parent"
    drive 2 "effect_vector.sh: error: $vector" effect_vector --run-predicate "$@"
    drive 2 "effect_vector.sh: error: $vector" effect_vector "$@" --vector "$tmp/parent"
    drive 2 "integrated_build.sh: error: $missing --arm" integrated_build --run-policy --packet "$tmp/parent" \
        --archive "$tmp/parent" --constraints
}

# A trial program reads its input from a pipe in its own folder. Its status
# is the status of the command, also if it leaves some input unread.
mkdir "$tmp/trial"
awk 'BEGIN{for(i=0;i<20000;i++) print i}' >"$tmp/numbers"
cat >"$tmp/feed.sh" <<'TRIAL'
set -eu
here=$1
cd "$2"
. "$here/integrated_host.sh"
feed numbers trial 5 sh -c 'test -p /dev/stdin && pwd >folder && cat' >copied
cmp numbers copied
[ "$(cat trial/folder)" -ef trial ]
code=0
feed numbers trial 5 sh -c 'exit "$1"' sh 26 || code=$?
[ "$code" = 26 ]
finished=yes
TRIAL
sh "$tmp/feed.sh" "$here" "$tmp" || {
    echo 'integrated_host_test.sh: a trial program got the wrong input or status' >&2
    exit 1
}

finished=yes
echo "Checked $runs commands in $modes modes."
