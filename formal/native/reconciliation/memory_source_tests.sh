#!/bin/sh
# Run memory_sources.sh on synthetic sources. The readers of the pinned
# files answer from the fixtures of body_observations and body_execution.
# The alignment profile is executed, with the controls of sail_packets.
# Needs jq and Z3 5.5.0.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 0 ] && [ "$#" != 3 ]; then
    echo 'usage: memory_source_tests.sh [BODY_OBSERVATIONS BODY_EXECUTION SAIL_PACKETS]' >&2
    exit 2
fi
tmp=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    if [ -n "$2" ]; then
        echo "$(CDPATH='' cd -- "$(dirname "$2")" && pwd)/$(basename "$2")"
        return
    fi
    mkdir "$tmp/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
REAL_JOIN=$(tool body_observations "${1:-}")
REAL_EXECUTE=$(tool body_execution "${2:-}")
REAL_PACKETS=$(tool sail_packets "${3:-}")
RULE=$here/body_observations/memory.jq
DATA=$tmp/data
export REAL_JOIN REAL_EXECUTE REAL_PACKETS RULE DATA
mkdir "$DATA" "$tmp/bin" "$tmp/archive" "$tmp/archive/arm64" "$tmp/sail"
echo '{}' >"$tmp/archive/arm64/observations.json"
for name in instrs64 v8_base builtins prelude; do echo "$name" >"$tmp/sail/$name.sail"; done
echo model >"$tmp/snapshot"

fixture=$here/body_observations/fixtures/memory.json
for key in inputs groups plan; do jq -c ".$key" "$fixture" >"$DATA/$key"; done
# The transfer helpers of one fixture and the profile helpers of the other.
jq -c --slurpfile own "$fixture" '.sources as $s | [$own[0].base[0],
    (["NewAccDesc", "CreateAccDescASIMD", "CreateAccDescGPR", "AlignmentEnforced", "TranslationRegime",
      "AArch64_UnalignedAccessFaults", "_get_SCTLR_EL1_Type_A"] | map({(.): $s[.]}) | add)]' \
    "$here/body_execution/fixtures/memory.json" >"$DATA/base"

cat >"$tmp/bin/snapshot" <<'STUB'
#!/bin/sh
case $1 in
    snapshot) gzip -c "$2" >"$3/armv9.c.gz" ;;
    model) cp "$2" "$3/armv9.c" ;;
    *) exit 1 ;;
esac
STUB
cat >"$tmp/bin/index" <<'STUB'
#!/bin/sh
[ "$1" = index ] && echo '[]'
STUB
cat >"$tmp/bin/join" <<'STUB'
#!/bin/sh
echo "$1" >>"$DATA/steps"
case $1 in
    memory-inputs|memory-base|memory-groups) cat "$DATA/${1#memory-}" ;;
    *) exec "$REAL_JOIN" "$@" ;;
esac
STUB
# Only the profile reaches the symbolic executor. The other texts of the
# fixture are names, which memory.jq answers.
cat >"$tmp/bin/execute" <<'STUB'
#!/bin/sh
echo "$1" >>"$DATA/steps"
case $1 in
    profiles) exec "$REAL_EXECUTE" "$@" ;;
    definitions)
        cp "$5" "$2"
        # The next tree cannot be written over a directory.
        if [ "$(cat "$DATA/fault")" = blocked ] && grep -q bad "$5"; then
            rm "$(dirname "$5")/trees"
            mkdir "$(dirname "$5")/trees"
        fi ;;
    # run.sh turns off the buffers of its children. A pipe takes small writes faster.
    *) text=$(jq -c --arg mode "$1" -f "$RULE" "$5") && printf '%s\n' "$text" >"$2" ;;
esac
STUB
cat >"$tmp/bin/helpers" <<'STUB'
#!/bin/sh
echo "$1" >>"$DATA/steps"
case $1 in
    sources)
        [ "$(cat "$2" "$3" "$4" | tr '\n' ' ')" = 'v8_base builtins prelude ' ] || { echo 'changed prelude' >&2; exit 1; }
        echo helpers ;;
    offsets)
        if grep -q bad "$2"; then
            case $(cat "$DATA/fault") in
                missing) "$DATA/none" "$@"; exit $? ;;
                killed) kill -9 $$ ;;
                silent) exit 1 ;;
            esac
            echo 'refused offsets' >&2
            exit 1
        fi
        echo 'offset programs' ;;
    alignment) printf 288 ;;
    *) exit 1 ;;
esac
STUB
cat >"$tmp/bin/challenges" <<'STUB'
#!/bin/sh
case $1 in
    plan) cat "$DATA/plan" ;;
    check) cp "$3" "$DATA/outcomes"; echo '["controls text",[["a",1]],["r1","r2","r3"]]' ;;
    *) exit 1 ;;
esac
STUB
cat >"$tmp/bin/packets" <<'STUB'
#!/bin/sh
if [ "$1" = controls ]; then "$REAL_PACKETS" "$@" | jq -c "$(cat "$DATA/change")"
else exec "$REAL_PACKETS" "$@"
fi
STUB
chmod +x "$tmp/bin"/*
SAIL_SNAPSHOT=$tmp/bin/snapshot HIDDEN_SOURCES=$tmp/bin/index BODY_OBSERVATIONS=$tmp/bin/join
BODY_EXECUTION=$tmp/bin/execute MEMORY_HELPERS=$tmp/bin/helpers MEMORY_CHALLENGES=$tmp/bin/challenges
SAIL_PACKETS=$tmp/bin/packets
export SAIL_SNAPSHOT HIDDEN_SOURCES BODY_OBSERVATIONS BODY_EXECUTION MEMORY_HELPERS MEMORY_CHALLENGES SAIL_PACKETS

modes='--memory-projection --guard-inputs'
runs=0
run() {
    rm -rf "$tmp/out"
    mkdir "$tmp/out"
    jq -cn --arg a "$tmp/archive" --arg b "$tmp/sail/instrs64.sail" --arg c "$tmp/snapshot" --arg mode "$2" \
        'if $mode == "--guard-inputs" then [$a, $b, $c] else {archive: $a, sail: $b, snapshot: $c} end' >"$tmp/out/options"
    : >"$DATA/steps"
    status=0
    "$1" "$here/memory_sources.sh" "$2" "$tmp/out" >"$tmp/log" 2>"$tmp/err" || status=$?
    runs=$((runs+1))
}
# A refusal leaves no result and stops before the step in the last argument.
stops() {
    for shell in sh bash; do
        for mode in $modes; do
            run "$shell" "$mode"
            test "$status" = 1
            test "$(head -n 1 "$tmp/err")" = "$1"
            test "$(ls "$tmp/out")" = options
            if grep -qx -- "$2" "$DATA/steps"; then exit 1; fi
        done
    done
}
passes() {
    for shell in sh bash; do
        run "$shell" --memory-projection
        test "$status" = 0
        jq -cS '[.modules, .terms, .observations]' "$here/body_observations/fixtures/memory_results.json" >"$tmp/want"
        jq -cS --slurpfile b "$tmp/out/terms" --slurpfile c "$tmp/out/observations" '[., $b[0], $c[0]]' "$tmp/out/modules" >"$tmp/got"
        cmp "$tmp/want" "$tmp/got" >&2
        jq -cS '.outcomes' "$here/body_observations/fixtures/memory_results.json" >"$tmp/want"
        jq -cS . "$DATA/outcomes" >"$tmp/got"
        cmp "$tmp/want" "$tmp/got" >&2
        run "$shell" --guard-inputs
        test "$status" = 0
        jq -cS '[.rows, .rows["20"]]' "$here/body_observations/fixtures/memory_results.json" >"$tmp/want"
        jq -cS --slurpfile b "$tmp/out/requests" '[., $b[0]]' "$tmp/out/rows" >"$tmp/got"
        cmp "$tmp/want" "$tmp/got" >&2
        jq -e --slurpfile inputs "$DATA/inputs" --slurpfile base "$DATA/base" \
            '. == $inputs[0][0] + $base[0][0] + $base[0][1]' "$tmp/out/sources" >/dev/null
    done
}
echo . >"$DATA/change"
echo none >"$DATA/fault"
passes

# Both sides of the profile change together. Each mode has to notice it on
# the unedited sources, before it runs a transfer or writes a file.
cp "$DATA/base" "$tmp/base"
edited() { jq -c "$1" "$tmp/base" >"$DATA/base"; if cmp -s "$tmp/base" "$DATA/base"; then exit 1; fi; }
edited '.[1].CreateAccDescASIMD |= [(.[0] | sub("accdesc.pan = true"; "accdesc.pan = false")),
    (.[1] | sub("zpan = true"; "zpan = false"))]'
stops 'unexpected ordinary access descriptor' sources
edited '.[1].AArch64_UnalignedAccessFaults |= [(.[0] | sub("AccessType_GCS"; "AccessType_GPR")),
    (.[1] | sub("zAccessType_GCS"; "zAccessType_GPR"))]'
stops 'wrong ordinary alignment fault profile' sources
edited '.[1]._get_SCTLR_EL1_Type_A[1] |= sub("INT64_C\\(1\\)"; "INT64_C(2)")'
stops 'symbolic difference in SCTLR_EL1.A' sources
cp "$tmp/base" "$DATA/base"
# So does a change of the controls in the packet program.
echo '.initial.SCTLR_EL1 += 2' >"$DATA/change"
stops 'unexpected retail alignment profile' sources
echo . >"$DATA/change"
# Both modes authenticate the offset and alignment helpers as well.
echo changed >"$tmp/sail/prelude.sail"
stops 'changed prelude' projections
echo prelude >"$tmp/sail/prelude.sail"
passes

# An edited helper is refused by its reader alone. A missing reader, a
# signal, a silent failure and a file that cannot be written stop the driver.
broken() {
    echo "$1" >"$DATA/fault"
    for shell in sh bash; do
        run "$shell" --memory-projection
        test "$status" = 1
        grep -Fq -- "$2" "$tmp/err"
        test "$(ls "$tmp/out")" = options
        if grep -qx memory-outcomes "$DATA/steps"; then exit 1; fi
    done
    echo none >"$DATA/fault"
}
broken missing 'failed run of the offsets reader (status 127)'
broken killed 'failed run of the offsets reader (status 137)'
broken silent 'failed run of the offsets reader (status 1)'
broken blocked trees
passes

# A program that ends with status 0 and prints nothing has failed.
printf '#!/bin/sh\nexit 0\n' >"$tmp/bin/mute"
chmod +x "$tmp/bin/mute"
for name in SAIL_SNAPSHOT HIDDEN_SOURCES BODY_OBSERVATIONS BODY_EXECUTION MEMORY_HELPERS MEMORY_CHALLENGES SAIL_PACKETS; do
    eval "program=\$$name"
    eval "$name=\$tmp/bin/mute"
    for mode in $modes; do
        [ "$name $mode" != 'MEMORY_CHALLENGES --guard-inputs' ] || continue
        for shell in sh bash; do
            run "$shell" "$mode"
            if [ "$status" != 1 ] || [ ! -s "$tmp/err" ] || [ "$(ls "$tmp/out")" != options ]; then
                echo "$shell passed $mode with a silent $name" >&2
                exit 1
            fi
        done
    done
    eval "$name=\$program"
done
passes
echo "Ran the memory driver $runs times on one accepted input, five changed inputs, four failures of a reader and seven silent programs."
finished=yes
