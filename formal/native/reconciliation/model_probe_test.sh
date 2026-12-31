#!/bin/sh
# Source model_probe.sh and make each program that it starts fail in turn.
# A failed step must end the caller, also inside `if`, `!`, `&&`, `||` and
# `$( )`, where the shell ignores `set -e`. A reader, compiler or model that
# ends with status 0 and does nothing must end it too. All three are
# stand-ins. sail_snapshot/test.sh checks the real reader.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
[ "$#" = 0 ] || { echo 'usage: model_probe_test.sh' >&2; exit 2; }
root=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
finished=
temporary=$(mktemp -d)
temporary=$(CDPATH='' cd -- "$temporary" && pwd -P)
trap 'status=$?; rm -rf "$temporary"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
cd "$temporary"
digest() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -c1-64; }

# A copy of the shell files with a small runtime library and probe.
mkdir here here/regenerated_branches here/branch_trials library gmp gmp/include gmp/lib tools readers
cp "$root/proof_host.sh" "$root/model_probe.sh" here/
echo 'int probe;' >here/branch_trials/probe.c
pin=$(digest here/branch_trials/probe.c)
sed "s/78c597a07a5324ecc14721396f0b788767d17a19b97d8e999b0b8558ac59ff2b/$pin/" "$root/model_probe.sh" >here/model_probe.sh
grep -q "$pin" here/model_probe.sh
for name in rts.c sail.c; do
    echo "int $name;" >"library/$name"
    pin=$(digest "library/$name")
    printf '{"%s":"%s"}\n' "$name" "$pin"
done | jq -s '{snapshot: add}' >here/regenerated_branches/runtime.json
echo 'int model;' >model
echo request >requests

# Every program counts its calls in the file `calls` and ends at call $FAIL
# with status $WITH.
for name in jq mv cp mkdir dirname cat; do
    printf '#!/bin/sh\n. "%s/count"\nexec "%s" "$@"\n' "$temporary" "$(command -v "$name")" >"tools/$name"
done
cat >count <<'EOF'
echo "$0" >>"$CALLS"
[ "$(wc -l <"$CALLS")" -ne "$FAIL" ] || exit "$WITH"
EOF
cat >tools/clang <<EOF
#!/bin/sh
. "$temporary/count"
output=armv9.o
while [ "\$#" -gt 0 ]; do [ "\$1" != -o ] || output=\$2; shift; done
printf '#!/bin/sh\n. "%s/count"\necho "[1]"\n' "$temporary" >"\$output"
chmod +x "\$output"
EOF
cat >readers/proof_archive <<EOF
#!/bin/sh
. "$temporary/count"
if command -v sha256sum >/dev/null; then sha256sum "\$2"; else shasum -a 256 "\$2"; fi | cut -c1-64
EOF
cat >readers/path_controls <<EOF
#!/bin/sh
. "$temporary/count"
exec /bin/cat "\$2"
EOF
cat >readers/branch_trials <<EOF
#!/bin/sh
. "$temporary/count"
echo reply
EOF
cat >readers/sail_snapshot <<EOF
#!/bin/sh
. "$temporary/count"
case \$1 in
instrument) echo '// observed'; exec /bin/cat "\$2" ;;
adapter) echo kind >"\$3/kind.h"; echo header >"\$3/arm_snapshot.h" ;;
continuous|segmented)
    for name in vector_sail.c vector_trace.h regenerated_run.h step_stream.h vector_continuous.h; do
        echo "// \$1" >"\$3/\$name"
    done ;;
*) exit 1 ;;
esac
EOF
chmod +x tools/* readers/*

# One step of a build with the observer or of the instruction cases.
cat >steps <<'EOF'
step() {
    case $1 in
    observer) probe_observer "$folder" "$library" snapshot continuous ;;
    object) probe_object "$folder" "$folder/../given.c" "$gmp" ;;
    local) probe_object "$folder" "$folder/armv9.c" "$gmp" "$folder/../given/armv9.o" ;;
    steps) probe_steps "$folder" "$gmp" continuous ;;
    digests) probe_digests "$folder" "$work/files" ;;
    entry) probe_entry "$folder" "$folder/armv9.c" "$requests" snapshot "$gmp" "$work/report" "$folder/../given/armv9.o" ;;
    text) probe_text "$work/report" ;;
    esac
    echo reached the end
}
EOF
cat >caller <<'EOF'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$PWD/here library=$PWD/library gmp=$PWD/gmp requests=$PWD/requests
. "$here/proof_host.sh"
. "$here/model_probe.sh"
. "$PWD/steps"
work=$PWD/work folder=$PWD/work/model
PATH=$PWD/tools:$PATH PROOF_READERS=$PWD/readers
export PATH PROOF_READERS
case $1 in
plain) step "$2" ;;
if) if step "$2"; then :; fi ;;
not) ! step "$2" || : ;;
and) step "$2" && : ;;
or) step "$2" || : ;;
value)
    answer=$(step "$2") || exit 1
    echo "$answer" ;;
esac
echo after
EOF

# run SHELL CONTEXT STEP CALL STATUS starts one step in which one program
# ends early.
run() {
    rm -rf work
    cp -R "before.$3" work
    : >calls
    status=0
    CALLS=$PWD/calls FAIL=$4 WITH=$5 "$1" caller "$2" "$3" >said 2>why || status=$?
}
shells=sh
if command -v bash >/dev/null; then shells='sh bash'; fi
mkdir start start/tmp start/model start/given
cp model start/model/armv9.c
cp model start/given.c
cp model start/given/armv9.c
echo object >start/given/armv9.o
trials=0 silent=0
# stopped CALL refuses a caller that went on after an ended program.
stopped() {
    if [ "$status" != 1 ] || grep -Eq '^(reached the end|after)$' said; then
        echo "went on after a failed program: $shell $context $step $(sed -n "$1p" calls)" >&2
        exit 1
    fi
}
for step in observer object local steps digests entry text; do
    mv start "before.$step"
    for shell in $shells; do
        for context in plain if not and or value; do
            run "$shell" "$context" "$step" 0 1
            [ "$status" = 0 ] && grep -q '^reached the end$' said && grep -q '^after$' said ||
                { echo "refused a correct step: $shell $context $step" >&2; cat why >&2; exit 1; }
            total=$(($(wc -l <calls)))
            cp calls names
            [ "$total" -gt 0 ] || { echo "no program ran in $step" >&2; exit 1; }
            call=1
            while [ "$call" -le "$total" ]; do
                run "$shell" "$context" "$step" "$call" 1
                stopped "$call"
                trials=$((trials+1))
                case $(sed -n "${call}p" names) in */readers/*|*/clang|./probe)
                    run "$shell" "$context" "$step" "$call" 0
                    stopped "$call"
                    silent=$((silent+1)) ;;
                esac
                call=$((call+1))
            done
        done
    done
    # The next step continues from the files of an accepted one.
    run sh plain "$step" 0 1
    mv work start
done

# Sourcing the file runs no step and prints nothing.
[ "$(sh -eu -c '. ./here/proof_host.sh; . ./here/model_probe.sh')" = '' ]
[ "$silent" -gt 0 ]
echo "stopped at each of $trials failed and $silent silent programs"
finished=yes
