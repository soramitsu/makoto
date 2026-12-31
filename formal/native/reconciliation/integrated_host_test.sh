#!/bin/sh
# Check how the integrated drivers read their options. The options that each
# mode requires, their order and the messages come from the Python hosts.
# A small reader takes the place of the Makoto readers, so no archive or
# build is needed. It reports the first request that follows the options.
# usage: [TEST_SHELL=bash] integrated_host_test.sh
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/integrated_host.XXXXXX")
shell=${TEST_SHELL:-sh}
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/readers" "$tmp/parent"
# The drivers read some pinned digests from the source tree before the
# options and the pinned plans after them. Every other request ends the
# run. CHANGED names a plan that has other bytes.
cat >"$tmp/readers/stand_in" <<'READER'
#!/bin/sh
case ${0##*/}:${1:-}:${2:-} in
proof_archive:text:*/parent/*) ;;
proof_archive:text:*) printf '%064d\n' 0; exit 0 ;;
proof_archive:read:*/"${CHANGED:-/}") echo "different bytes for $CHANGED" >&2; exit 1 ;;
proof_archive:read:*/constraint_guards/profile.json | proof_archive:read:*/memory_receipt/profile.json | \
    proof_archive:read:*/overlap_choices/claims.json | proof_archive:read:*/conversion_decoder/profile.json)
    cat "$2"
    exit 0 ;;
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
    PROOF_READERS=$tmp/readers "$shell" "$here/$driver.sh" "$@" >"$tmp/out" 2>"$tmp/err" </dev/null || code=$?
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
            # The Python hosts compare these plans while they are imported.
            plans=constraint_guards/profile.json
            case $driver in
            integrated_proof) plans="$plans memory_receipt/profile.json overlap_choices/claims.json" ;;
            integrated_float_trials) plans="$plans conversion_decoder/profile.json" ;;
            esac
            for CHANGED in $plans; do
                export CHANGED
                drive 1 "different bytes for $CHANGED" "$driver" "$@"
            done
            unset CHANGED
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
mkdir "$tmp/archive"
cat >"$tmp/archive/proof_archive" <<'READER'
#!/bin/sh
# read FILE LIMIT [SHA256]
[ "$1" = read ] && { [ $# -lt 4 ] || [ -n "$4" ]; } && cat "$2"
READER
chmod +x "$tmp/archive/proof_archive"
cat >"$tmp/feed.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
cd "$2"
. "$here/integrated_host.sh"
feed numbers trial 5 sh -c 'test -p /dev/stdin && pwd >folder && cat' >copied
cmp numbers copied
[ "$(cat trial/folder)" -ef trial ]
code=0
feed numbers trial 5 sh -c 'exit "$1"' sh 26 || code=$?
[ "$code" = 26 ]
refused() { if "$@" 2>/dev/null; then echo "accepted $*" >&2; exit 1; fi; }
refused feed missing trial 5 cat
# A byte range stops when its file cannot be read. It ends tail early.
[ "$(span numbers 2 9 | od -An -c | tr -d ' ')" = '1\n2\n3\n4' ]
refused span missing 0 5
span missing 3 3
# An empty digest is a lookup that failed. It must not skip the check.
echo text >source
take source copy 100
cmp source copy
lost() { (take source other 100 "$(false)"); }
refused lost
refused same '' ''
# An empty list has lost its rows.
echo '{"names":["a","b"],"none":[]}' >lists
[ "$(listed '.names[]' lists | tr '\n' ' ')" = 'a b ' ]
missing() { (listed "$1" lists); }
refused missing '.none[]'
refused missing '.names['
refused same a b
same a a
finished=yes
TRIAL
PROOF_READERS=$tmp/archive "$shell" "$tmp/feed.sh" "$here" "$tmp" || {
    echo 'integrated_host_test.sh: a lost failure or a wrong trial input or status' >&2
    exit 1
}

# A control counts a refusal only if the check itself refused. An error of
# the run must stop the driver, whatever the changed input is.
mkdir "$tmp/controls"
cat >"$tmp/controls/helper_syntax" <<'READER'
#!/bin/sh
for request do :; done
[ ! -f "$request" ] || request=$(cat "$request")
case $request in
accept) echo tree ;;
silent) ;;
refuse) echo 'wrong tree' >&2; exit 1 ;;
wordless) exit 1 ;;
usage) echo 'usage' >&2; exit 2 ;;
crash) kill -SEGV $$ ;;
loop) ulimit -t 1; while :; do :; done ;;
esac
READER
cat >"$tmp/controls/json_packets" <<'READER'
#!/bin/sh
# texts FILE DIRECTORY writes the text of a body.
[ "$1" = texts ] || exit 1
cp "$2" "$3/00000" && echo keys
READER
cat >"$tmp/controls/proof_archive" <<'READER'
#!/bin/sh
echo Bit
READER
chmod +x "$tmp/controls"/*
cat >"$tmp/controls.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/effect_host.sh"
unset KAMOTSU MAKOTO_DRIVER
export KAMOTSU=/nonexistent
copied() {
    cp "$work/absent" "$work/copy"
    proof_call "$work/reply" helper_syntax "$1"
}
packet() { proof_call "$work/reply" json_packets lines; }
absent_tool() {
    mktree "$work/copy" 2>&1
    proof_call "$work/reply" helper_syntax "$1"
}
body() { effect_trees sail "$work/body" "$work/lines"; }
wrong_name() { helper_tree "$work/tree" Zero "$work/body" false; }
printf '%s' "$3" >"$work/body"
case $2 in
refuses) if refuses helper_syntax "$3"; then accepted=false; else accepted=true; fi ;;
missing) if refuses absent_reader "$3"; then accepted=false; else accepted=true; fi ;;
unread) if refuses helper_syntax "$work/absent" "$3"; then accepted=false; else accepted=true; fi ;;
unwritten)
    mkdir "$work/refused"
    if refuses helper_syntax "$3"; then accepted=false; else accepted=true; fi
    ;;
*) control "$2" "$3" ;;
esac
echo "accepted=$accepted"
finished=yes
TRIAL
# judged VERDICT COMMAND BEHAVIOR. An empty verdict is a stopped driver.
judged() {
    code=0
    PROOF_READERS=$tmp/controls "$shell" "$tmp/controls.sh" "$here" "$2" "$3" >"$tmp/out" 2>"$tmp/err" || code=$?
    verdict=$(sed -n 's/^accepted=//p' "$tmp/out")
    if [ "$verdict" != "$1" ] || { [ -z "$1" ] && [ "$code" != 1 ]; } || { [ -n "$1" ] && [ "$code" != 0 ]; }; then
        echo "control $2 $3: expected '$1', received '$verdict' and exit $code" >&2
        cat "$tmp/err" >&2
        exit 1
    fi
    judgments=$((judgments+1))
}
judgments=0
for command in refuses body; do
    judged true "$command" accept
    judged false "$command" refuse
    judged false "$command" wordless
    for behavior in silent usage crash loop; do judged '' "$command" "$behavior"; done
done
judged false wrong_name accept
for behavior in accept refuse; do
    for command in missing unread unwritten copied packet absent_tool; do judged '' "$command" "$behavior"; done
done

# A reader that prints nothing has failed, also when it ends with 0. Only
# the copy of an empty file is empty.
mkdir "$tmp/silent"
printf '#!/bin/sh\n' >"$tmp/silent/proof_archive"
chmod +x "$tmp/silent/proof_archive"
for name in json_packets operand_audit arm_sources helper_syntax; do
    cp "$tmp/silent/proof_archive" "$tmp/silent/$name"
done
cat >"$tmp/silent.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/effect_host.sh"
code=0
: >"$work/void"
echo '{"a":[1]}' >"$work/data/report.json"
opt_out='' opt_archive=$work/data
stopped() {
    ("$@") >"$work/shown" 2>"$work/reason" || code=$?
    if [ "$code" = 0 ] || [ ! -s "$work/reason" ]; then echo "$* has status $code" >&2; exit 1; fi
    code=0
}
report=$work/data/report.json
stopped archive_answer digest "$report"
stopped sha "$report"
stopped proof_value "$report" /a
stopped proof_json "$report" /a
stopped proof_pinned key "$work/data" 0
stopped deliver 0
stopped take "$report" "$work/copy" 100
stopped take "$report" "$work/copy" 100 0
stopped take "$work/void" "$work/copy" 100 0
stopped json "$work/copy" '[$1]' "$report"
stopped effect_trees sail "$report" "$work/copy"
take "$work/void" "$work/copy" 100
proof_reject() { echo 1 1 >"$work/tmp/lines"; : >"$work/tmp/false.log"; }
stopped rejected "$work" '' "$report"
finished=yes
TRIAL
KAMOTSU=/nonexistent PROOF_READERS=$tmp/silent "$shell" "$tmp/silent.sh" "$here"

# A trial has a wrong answer only if its programs ran and gave one. A caller
# that sets refusal_status can tell that from a run that failed.
mkdir "$tmp/programs" "$tmp/judges"
trial_program() { printf '#!/bin/sh\n%s\n' "$2" >"$tmp/programs/$1" && chmod +x "$tmp/programs/$1"; }
events=': >"${1:-/dev/null}"'
trial_program right "$events; cat"
trial_program other "$events; cat >/dev/null; echo other"
trial_program status "$events; cat; exit 3"
trial_program words "$events; cat; echo words >&2"
trial_program crash "$events; "'kill -SEGV $$'
trial_program loop "$events; ulimit -t 1; while :; do :; done"
: >"$tmp/programs/blocked"
# The readers give the reason of a wrong state and the text of a failure.
cat >"$tmp/judges/trial_traces" <<'READER'
#!/bin/sh
case $1 in
difference) echo 'different state' ;;
failure) echo "$2 $3" ;;
esac
READER
cat >"$tmp/judges/joint_sites" <<'READER'
#!/bin/sh
# frames FOLDER COUNT NAME...: the clean replies
[ "$1" = frames ] && [ "$3" -gt 0 ] && cat "$2"/*.clean && exit 0
echo no replies
READER
cat >"$tmp/judges/memory_receipt" <<'READER'
#!/bin/sh
# compare PLAN PACKET REPLIES
if cmp -s "$3" "$4"; then echo same; exit 0; fi
if [ "$(cat "$4")" = 'no replies' ]; then echo same; exit 0; fi
echo 'different replies' >&2
exit 1
READER
printf '#!/bin/sh\necho text\n' >"$tmp/judges/proof_archive"
chmod +x "$tmp/judges"/*
cat >"$tmp/trials.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/integrated_host.sh"
created=$work
. "$here/effect_host.sh"
[ "$work" = "$created" ]
. "$here/float_traces.sh"
. "$here/memory_trials.sh"
[ -z "$4" ] || refusal_status=$4
stage=$work/stage
mkdir "$stage"
floats() {
    mkdir "$stage/trials"
    echo input >"$stage/trials/000001.in"
    echo input >"$stage/trials/000001.want"
    first_program=$1 second_program=$2
    run_traces "$stage/trials"
}
# Two jobs of the packet, on the links of both builds.
moves() {
    mkdir -p "$work/links/combined" "$work/links/policy"
    for kind in combined policy; do
        ln -s "$1" "$work/links/$kind/clean"
        ln -s "$2" "$work/links/$kind/monitored"
    done
    printf 'first\nsecond\n' >"$stage/packet"
    printf '[["combined",0,6],["policy",6,%s]]\n' "${3:-13}" >"$stage/jobs"
    memory_replies
}
"$2" "$3/right" "$5" ${6:+"$6"}
finished=yes
TRIAL
# trialled STATUS COMMAND PROGRAM [END]: with and without a refusal status
trialled() {
    for given in 44 ''; do
        expect=$1
        [ "$expect" != 44 ] || expect=${given:-1}
        code=0
        PROOF_READERS=$tmp/judges "$shell" "$tmp/trials.sh" "$here" "$2" "$tmp/programs" "$given" \
            "$tmp/programs/$3" ${4:+"$4"} >"$tmp/out" 2>"$tmp/err" || code=$?
        if [ "$code" != "$expect" ] || { [ "$code" != 0 ] && [ ! -s "$tmp/err" ]; }; then
            echo "$2 with the program $3: expected exit $expect, received $code" >&2
            cat "$tmp/err" >&2
            exit 1
        fi
        judgments=$((judgments+1))
    done
}
for command in floats moves; do
    trialled 0 "$command" right
    for program in status words; do trialled 44 "$command" "$program"; done
    for program in crash loop blocked absent; do trialled 1 "$command" "$program"; done
done
trialled 44 floats other
# A packet that is shorter than its last job is not an answer.
trialled 1 moves right 14

# The link runs in another folder, but --clang belongs to the folder of the
# caller. A bare name must not find a program in PATH. The stand-in writes a
# program that prints the path of its compiler.
mkdir -p "$tmp/link/tools" "$tmp/link/path" "$tmp/link/empty/include"
cat >"$tmp/link/tools/clang" <<'COMPILER'
#!/bin/sh
for output do :; done
printf '#!/bin/sh\necho "%s"\n' "$0" >"$output"
chmod +x "$output"
COMPILER
chmod +x "$tmp/link/tools/clang"
cp "$tmp/link/tools/clang" "$tmp/link/path/clang"
echo input >"$tmp/link/input"
cat >"$tmp/link.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/effect_host.sh"
boot_library() { mkdir "$2"; }
cd "$2"
boot_link packet input empty "$3" trial input input "$work/output"
cat "$work/output"
finished=yes
TRIAL
# linked STATUS TEXT CLANG expects the compiler or the reason.
linked() {
    code=0
    PATH=$tmp/link/path:$PATH KAMOTSU=/nonexistent PROOF_READERS=$tmp/controls \
        "$shell" "$tmp/link.sh" "$here" "$tmp/link" "$3" >"$tmp/out" 2>&1 || code=$?
    if [ "$code" != "$1" ] || [ "$(tail -n 1 "$tmp/out")" != "$2" ]; then
        echo "compiler $3: expected exit $1 with: $2" >&2
        echo "Received exit $code with: $(tail -n 1 "$tmp/out")" >&2
        exit 1
    fi
}
folder=$(CDPATH='' cd -- "$tmp/link" && pwd -P)
linked 0 "$folder/tools/clang" tools/clang
linked 0 "$folder/tools/clang" "$tmp/link/tools/clang"
linked 1 'missing compiler' clang
linked 1 'missing compiler' tools
linked 1 'missing compiler' tools/absent
cp "$tmp/link/tools/clang" "$tmp/link/clang"
linked 0 "$folder/clang" clang

# The policy profile must have its pinned digest, name the joint build as
# its parent and repeat the released runtime files. The stand-in passes
# the pin on as the digest of the unchanged profile.
mkdir "$tmp/policy"
cat >"$tmp/policy/proof_archive" <<'READER'
#!/bin/sh
case $1 in
text) jq -er --arg name "${3#/}" '.[$name]' "$2" ;;
read) [ "$4" = "$(jq -r .policy "$PINNED")" ] && cat "$2" ;;
esac
READER
chmod +x "$tmp/policy/proof_archive"
cat >"$tmp/parent.sh" <<'TRIAL'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1
. "$here/integrated_host.sh"
joint_parent
finished=yes
TRIAL
# parent STATUS MESSAGE [FILE EDIT] runs the check on an edited copy.
parent() {
    rm -rf "$tmp/tree"
    mkdir -p "$tmp/tree/constraint_guards" "$tmp/tree/joint_build" "$tmp/tree/top_probes"
    cp "$here/integrated_host.sh" "$here/proof_host.sh" "$tmp/tree/"
    for file in constraint_guards/profile.json joint_build/profile.json top_probes/abi.json; do
        cp "$here/$file" "$tmp/tree/$file"
    done
    if [ $# -gt 2 ]; then
        jq "$4" "$here/$3" >"$tmp/tree/$3"
        if cmp -s "$here/$3" "$tmp/tree/$3"; then echo "empty edit $4" >&2; exit 1; fi
    fi
    code=0
    PINNED=$here/joint_build/profile.json PROOF_READERS=$tmp/policy "$shell" "$tmp/parent.sh" "$tmp/tree" \
        2>"$tmp/err" || code=$?
    if [ "$code" != "$1" ] || [ "$(tail -n 1 "$tmp/err")" != "$2" ]; then
        echo "joint parent ${4:-}: expected exit $1 with: $2" >&2
        echo "Received exit $code with: $(tail -n 1 "$tmp/err")" >&2
        exit 1
    fi
}
drift='different joint parent'
parent 0 ''
parent 1 "$drift" constraint_guards/profile.json '.parent|="0"+.[1:]'
parent 1 "$drift" constraint_guards/profile.json '.runtime["rts.c"]|="0"+.[1:]'
parent 1 "$drift" constraint_guards/profile.json 'del(.runtime["elf.h"])'
parent 1 "$drift" joint_build/profile.json '.report|="0"+.[1:]'
parent 1 "$drift" joint_build/profile.json '.originalRuntime|="0"+.[1:]'
parent 1 "$drift" top_probes/abi.json '.runtime["sail.c"]|="0"+.[1:]'
parent 1 "$drift" top_probes/abi.json '.runtime["cJSON.h"]|="0"+.[1:]'
parent 1 '' joint_build/profile.json '.policy|="0"+.[1:]'
# The digest itself comes from the original host.
[ "$(jq -r .policy "$here/joint_build/profile.json")" = \
    "$(openssl dgst -sha256 -r "$here/constraint_guards/profile.json" | cut -d ' ' -f 1)" ]

finished=yes
echo "Checked $runs commands in $modes modes and $judgments controls with $shell."
