#!/bin/sh
# Exercise the Learn entry point directly, or use an assembled Kamotsu.
# Usage: sh toolchain/learn/command-check.sh MAKOTO_SEED [KAMOTSU]
set -eu
case $# in 1|2) ;; *) exit 2 ;; esac
seed=$1
driver=${2:-}
case "$seed" in /*) ;; *) seed=$PWD/$seed ;; esac
case "$driver" in ''|/*) ;; *) driver=$PWD/$driver ;; esac
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
out=$tmp/command
if [ -z "$driver" ]; then
    sh toolchain/build-tool.sh "$seed" toolchain/learn/command_test.mkt "$out" --host \
        --std 'bytes byte_index decimal directory hex little_endian path utf8 json json_string json_text json_value json_object byte_writer json_order fs unicode' -- \
        toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value toolchain/certify/cert_report \
        toolchain/commands/cmd_help toolchain/commands/cmd_lessons toolchain/commands/cmd_report \
        toolchain/learn/big/observations toolchain/learn/big/inspect_output toolchain/learn/big/saved_search toolchain/learn/learn_command
fi
# The independent reader has its own schema validation and best-row selection.
sh toolchain/learn/big/build.sh "$seed" "$tmp/oracle" trace
cd "$tmp"
mkdir empty
call() {
    format=$1
    pin=$2
    shift 2
    if [ -z "$driver" ]; then
        "$out" "$format" "$pin" "$@"
    else
        if [ "$pin" = pinned ]; then
            set -- --expect-review sha256:1111111111111111111111111111111111111111111111111111111111111111 "$@"
        fi
        "$driver" --message-format "$format" --package empty learn "$@"
    fi
}
status() {
    want=$1
    shift
    rc=0
    call "$@" > actual 2> error || rc=$?
    if [ "$rc" != "$want" ]; then cat actual error >&2; exit 1; fi
}
cat > original <<'EOF'
{"schema":"makoto.learn.observations.v1","item":"cost::loss","input_types":["i32"],"output_type":"i32","teacher_model":"sha256:1","domain":{"kind":"box","min":["0"],"max":["11"]},
"observations":[
{"value":"9","input":["0"]},
{"value":"18","input":["1"]},
{"value":"7","input":["2"]},
{"value":"6","input":["3"]},
{"value":"22","input":["4"]},
{"value":"4","input":["5"]},
{"value":"1","input":["6"]},
{"value":"-3","input":["7"]},
{"value":"-2","input":["8"]},
{"value":"-3","input":["9"]},
{"value":"15","input":["10"]},
{"value":"6","input":["11"]}],
"outside_domain":[]}
EOF
cp original run.json
for mode in human json; do
    status 0 "$mode" none --inspect run.json
    test ! -s error
    cmp original run.json
    case "$mode" in
        json)
            ./oracle --json --inspect run.json > expected
            grep -Fq '"best":{"evaluation":7,"input":["7"],"value":"-3"}' actual
            grep -Fq '"evaluations":12' actual ;;
        human)
            ./oracle --inspect run.json > expected
            grep -Fxq 'Best measured output -3 at [7], evaluation 8 of 12.' actual ;;
    esac
    cmp expected actual
done
# Compare the independent reader on the other saved domain shapes,
# including empty and excluded rows. Keep the document read-only.
compare_reports() {
    cp run.json before
    for format in human json; do
        status 0 "$format" none --inspect run.json
        test ! -s error
        if [ "$format" = json ]; then
            ./oracle --json --inspect run.json > expected
        else
            ./oracle --inspect run.json > expected
        fi
        cmp expected actual
        cmp before run.json
    done
}
cat > run.json <<'EOF'
{"schema":"makoto.learn.observations.v1","item":"samples::energy","input_types":["&[u8]"],"output_type":"u64","teacher_model":"m","domain":{"kind":"sequence","rows":4,"features":["length"],"feature_min":[1],"digest":"d"},"observations":[{"index":3,"value":"1"}],"outside_domain":[]}
EOF
compare_reports
grep -Fq '"best":{"evaluation":0,"index":3,"value":"1"}' actual
cat > run.json <<'EOF'
{"schema":"makoto.learn.observations.v1","item":"cost::loss","input_types":["i32"],"output_type":"u64","teacher_model":"m","domain":{"kind":"numeric","rows":4,"digest":"d"},"observations":[{"index":3,"input":["1"],"value":"4"},{"index":0,"input":["1"],"value":"2"}],"outside_domain":[]}
EOF
compare_reports
grep -Fq '"best":{"evaluation":1,"index":0,"input":["1"],"value":"2"}' actual
cat > run.json <<'EOF'
{"schema":"makoto.learn.observations.v1","item":"cost::loss","input_types":["BigInt"],"output_type":"BigInt","teacher_model":"m","domain":{"kind":"box","min":["0"],"max":[null]},"observations":[],"outside_domain":[{"input":["-1"],"value":"-2"}]}
EOF
compare_reports
grep -Fq '"best":null' actual
grep -Fq '"evaluations":0' actual
grep -Fq '"outside_domain":[{"input":["-1"],"value":"-2"}]' actual
for bad in empty array object truncated duplicate outside missing; do
    case "$bad" in
        empty) : > run.json ;;
        array) echo '[]' > run.json ;;
        object) echo '{}' > run.json ;;
        truncated) head -c 90 original > run.json ;;
        duplicate) sed 's/"input":\["11"\]/"input":["0"]/' original > run.json ;;
        outside) sed 's/"input":\["11"\]/"input":["12"]/' original > run.json ;;
        missing) rm run.json ;;
    esac
    status 1 json none --inspect run.json
    grep -Fq '"code":"K0603","kind":"diagnostic"' actual
    grep -Fq 'run.json' actual
    test "$(wc -l < actual)" -eq 1
    if grep -Fq '"kind":"learn"' actual; then exit 1; fi
    test ! -s error
done
status 1 human none --inspect run.json
test ! -s actual
grep -Fq 'error[K0603]' error
cp original run.json
status 2 human none --inspect
grep -Fq -- '--inspect takes one file' error
status 2 human none --inspect run.json extra
status 2 human pinned --inspect run.json
grep -Fq -- '--expect-review' error
status 2 json none --unknown-learn-mode
if [ -z "$driver" ]; then
    grep -Fq '"code":"K0001"' actual
    grep -Fq 'expected --inspect followed by a saved search' actual
else
    # The assembled command parses general options outside inspection.
    # Usage diagnostics go to stderr even with --message-format json.
    test ! -s actual
    test "$(head -1 error)" = 'error[K0001]: expected a value after `--unknown-learn-mode`'
    no_teacher() {
        status 2 json none "$@"
        test ! -s actual
        test "$(head -1 error)" = 'error[K0001]: learn requires exactly one of --item MODULE::FN and --examples FILE'
    }
    no_teacher
    no_teacher --as m::x
    no_teacher --max-error 1
    no_teacher --samples 8 --max-error 0 --discover
    test -z "$(ls -A empty)"
fi
cmp original run.json
echo 'Learn command inspection checks passed'
