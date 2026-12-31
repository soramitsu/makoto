# shellcheck shell=sh disable=SC2154,SC2034
# Functions of decode_bodies.sh for edited inputs. Every edit must be
# refused by the reader that handles the original.

# The 22 edits of the reached definitions.
body_controls() {
    ask "$join" controls "$names/edits.json" "$names/targets.json" "$work/found" \
        "$work/pairs" "$work/collected" >"$work/request"
    ask "$programs" controls "$work/request" >"$work/controls"
    ask "$join" kinds "$work/controls" >"$work/kinds"
    i=0
    while read -r kind; do
        if test "$kind" = decoder; then
            if ! refuses edited_decoder "$i"; then
                fail "accepted edit $(jq -r ".[$i][0]" "$work/controls")"
            fi
            ask "$join" refused "$work/controls" "$i" "$work/refusal"
        fi
        i=$((i+1))
    done <"$work/kinds"
    ask "$join" executions "$names/targets.json" "$work/controls" >"$work/request"
    execution states "$work/request" >"$work/states"
    ask "$join" outcomes "$work/controls" "$work/states"
}
edited_decoder() {
    step request "$join" trial "$names/enums.json" "$work/controls" "$1" || return $?
    "$programs" paths "$work/request" || return $?
}

changed_decoder() {
    step request "$join" damaged "$names/enums.json" "$work/plan" "$1" || return $?
    "$programs" paths "$work/request" || return $?
}
changed_binding() {
    step request "$join" bindings "$work/plan" "$work/left" "$work/right" "$1" || return $?
    "$programs" verify "$work/request" || return $?
}
# A file that cannot be read is refused without a word about its digest.
unreadable() {
    status=0
    text=$("$join" with-bodies "$here" "$work/empty" "$1" 2>&1) || status=$?
    test "$status" -le 1 || fail "failed run of $(basename "$join") (status $status)"
    if test "$status" = 1 && test -z "$text"; then printf true; else printf false; fi
}
kernel_example() {
    kernel=${KERNEL_BUNDLE:-$(tool kernel_bundle)}
    carry=${CARRY_AUDIT:-$(tool carry_audit)}
    tools=$(CDPATH='' cd -- "$LEAN_BIN" && pwd -P)
    ask "$join" bindings "$work/plan" "$work/left" "$work/right" 0 >"$work/request"
    ask "$programs" render "$work/request" >"$work/rendered"
    ask "$join" example-files "$here" "$work/rendered" "$work/plan" >"$work/files"
    replay "$work/files" "$work/proof" 2 65536 0 >&2
    : >"$work/verdicts"
    n=$(jq '.[7]|length' "$work/plan")
    i=0
    while test "$i" -lt "$n"; do
        jq -j --argjson i "$i" '"import BodyFunctions\nopen NiuePay.Body\nexample : "
            + .[7][$i] + " := by decide +kernel\n"' "$work/plan" >"$work/proof/Changed.lean"
        status=0
        (cd "$work/proof" && LEAN_PATH=$work/proof "$tools/lean" -j1 Changed.lean) \
            >"$work/stdout" 2>"$work/stderr" || status=$?
        cat "$work/stdout" "$work/stderr" >"$work/text"
        jq -nc --argjson rc "$status" --rawfile text "$work/text" '[$rc,$text]' >>"$work/verdicts"
        i=$((i+1))
    done
    jq -sjc . "$work/verdicts"
}
archived() {
    check=${TRAJECTORY_CHECKS:-$(tool trajectory_checks)}
    carry=${carry:-${CARRY_AUDIT:-$(tool carry_audit)}}
    dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
    folder=$MAKOTO_TEST_CORRESPONDENCE
    direct_sources "$folder/trajectory.json" "$work/base"
    assemble "$work/base" "$folder/bodies.json" "$folder/effects.json" "$work/files"
    count=$(ask "$carry" count "$work/files")
    printf '[%s,[' "$count"
    n=$(jq '.[8]|length' "$work/plan")
    i=0
    while test "$i" -lt "$n"; do
        marker=$(jq -r --argjson i "$i" '.[8][$i][1]' "$work/plan")
        side=$(jq --argjson i "$i" '.[8][$i][0]' "$work/plan")
        if test "$side" = 0; then file=bodies; else file=effects; fi
        ask "$join" marked "$folder/$file.json" "$marker" >"$work/changed"
        # A copy that was cut short would be refused as well.
        size=$(wc -c <"$folder/$file.json")
        test "$(wc -c <"$work/changed")" -eq "$size" || fail "incomplete copy of $file.json"
        test "$i" = 0 || printf ,
        reason "$join" "with-$file" "$here" "$work/empty" "$work/changed"
        i=$((i+1))
    done
    printf '],'
    echo '{"BodyPlan":""}' >"$work/shadow"
    reason "$join" with-bodies "$here" "$work/shadow" "$folder/bodies.json"
    printf ']'
}

# The decoder plan of reader_checks against the published readers.
reader_controls() {
    reader=${READER_CHECKS:-$(tool reader_checks)}
    condition=${CONDITION_PROGRAMS:-$(tool condition_programs)}
    ask "$reader" reader-plan "$here/reader_checks/fixtures/inputs.json" >"$work/plan"
    echo '{}' >"$work/empty"
    ask "$join" examples "$names/enums.json" "$work/plan" >"$work/request"
    ask "$programs" paths "$work/request" >"$work/answers"
    ask "$join" run "$names/targets.json" "$work/answers" 1 0 >"$work/request"
    ask "$programs" formula "$work/request" >"$work/left"
    ask "$join" run "$names/targets.json" "$work/answers" 1 1 >"$work/request"
    ask "$programs" formula "$work/request" >"$work/right"
    dd if=/dev/zero of="$work/large" bs=1 count=0 seek=1048577 2>/dev/null
    ln -s "$here/decode_bodies.sh" "$work/link"
    mkfifo "$work/pipe"
    {
        printf '['
        ask "$join" arguments "$work/answers"
        printf ',['
        for i in 0 1 2; do
            jq -j --argjson i "$i" '.[2][$i]' "$work/plan" >"$work/generated"
            reason condition_declarations "$work/generated"
            printf ,
        done
        # The index after the last edit is the reserved condition.
        n=$(jq '.[3]|length' "$work/plan")
        i=0
        while test "$i" -le "$n"; do
            reason changed_decoder "$i"
            printf ,
            i=$((i+1))
        done
        jq -c '.[5]' "$work/plan" >"$work/term"
        reason "$programs" term "$work/term"
        ask changed_binding 1 >/dev/null
        for i in 2 3; do printf ,; reason changed_binding "$i"; done
        n=$(jq '.[6]|length' "$work/plan")
        i=0
        while test "$i" -lt "$n"; do
            jq -j --argjson i "$i" '.[6][$i]' "$work/plan" >"$work/malformed"
            for key in bodies effects; do
                printf ,
                reason "$join" "with-$key" "$here" "$work/empty" "$work/malformed"
            done
            i=$((i+1))
        done
        printf '],['
        unreadable "$work/large"
        printf ,
        unreadable "$work/link"
        printf ,
        unreadable "$work/pipe"
        printf '],'
        if test -n "${LEAN_BIN:-}"; then kernel_example; else printf null; fi
        printf ,
        if test -n "${MAKOTO_TEST_CORRESPONDENCE:-}"; then archived; else printf null; fi
        printf ']'
    } >"$work/observed"
    ask "$reader" reader "$work/observed"
}

# The runtime helpers of the no-fold experiment.
probe() {
    step request "$join" "probe$1" "$names/enums.json" "$work/plan" "$2" || return $?
    step answer "$programs" paths "$work/request" || return $?
}
primitive() {
    if refuses probe "$1" "$2"; then printf '[false]'
    else
        printf '[true,'
        jq -jc '.[0][1][2][0]' "$work/answer"
        printf ']'
    fi
}
# The answer of the first probe tells whether the helpers are admitted.
admitted() {
    if refuses probe "$1" 0; then printf false; else printf true; fi
}
helpers() {
    keep mapped "$views" mapping "$work/reference0" "$1" || return $?
    keep mapped "$views" mapping "$work/reference1" "$2" || return $?
    keep runtime "$reader" runtime "$3" "$4" || return $?
}
helped() {
    if refuses helpers "$@"; then printf '[false]'; else printf '[true,null]'; fi
}
# The four sources as given, then every edit of one of them.
helper_edits() {
    printf '['
    helped "$@"
    ask "$reader" helper-edits "$@" >"$work/edits"
    n=$(jq length "$work/edits")
    j=0
    while test "$j" -lt "$n"; do
        jq -j --argjson j "$j" '.[$j][1]' "$work/edits" >"$work/edit"
        side=$(jq --argjson j "$j" '.[$j][0]' "$work/edits")
        one=$1 two=$2 three=$3 four=$4
        case $side in
            0) one=$work/edit ;;
            1) two=$work/edit ;;
            2) three=$work/edit ;;
            3) four=$work/edit ;;
            *) fail 'unexpected helper edit' ;;
        esac
        printf ,
        helped "$one" "$two" "$three" "$four"
        j=$((j+1))
    done
    printf ']'
}
primitive_controls() {
    reader=${READER_CHECKS:-$(tool reader_checks)}
    views=${COMPILER_VIEWS:-$(tool compiler_views)}
    ask "$reader" primitive-plan >"$work/plan"
    ask "$reader" references >"$work/references"
    for i in 0 1 2 3; do
        jq -j --argjson i "$i" '.[$i]' "$work/references" >"$work/reference$i"
    done
    printf 'unit main(void) {return UNIT;}' >"$work/other"
    : >"$work/none"
    {
        printf '[['
        admitted ''
        printf ,
        primitive '' 0
        printf ,
        primitive '' 1
        if refuses "$reader" nofold "$work/other"; then printf ',[false],'; else printf ',[true],'; fi
        helped "$work/none" "$work/none" "$work/none" "$work/none"
        printf '],'
        helper_edits "$work/reference0" "$work/reference1" "$work/reference2" "$work/reference3"
        printf ,
        if test -n "${MAKOTO_NOFOLD_C:-}" && test -n "${MAKOTO_PRIOR:-}"; then emulator; else printf null; fi
        printf ']'
    } >"$work/observed"
    ask "$reader" primitives "$work/observed"
}
# The authenticated model and library supply the same four sources. The
# commands take the scope as an argument, so the default is tried again
# after each use and after a refusal.
emulator() {
    execute=${BODY_EXECUTION:-$(tool body_execution)}
    ask "$reader" nofold "$MAKOTO_NOFOLD_C" >"$work/profile"
    ask "$views" index "$MAKOTO_NOFOLD_C" >"$work/spans"
    sh "$here/sail_library/stage.sh" "$MAKOTO_PRIOR/inputs/releases/sail-0.19.tbz" "$work/lib" >/dev/null
    for i in 0 1; do
        name=$(jq -r --argjson i "$i" '.helpers[$i]' "$work/profile")
        ask "$join" definition "$MAKOTO_NOFOLD_C" "$work/spans" "$name" >"$work/helper$i"
    done
    printf '['
    helper_edits "$work/helper0" "$work/helper1" "$work/lib/sail.c" "$work/lib/sail.h"
    printf ',['
    n=$(jq '.[0]|length' "$work/plan")
    i=0
    while test "$i" -lt "$n"; do
        test "$i" = 0 || printf ,
        primitive -nofold "$i"
        i=$((i+1))
    done
    execution states-nofold "$here/body_observations/fixtures/integers.json" >"$work/states"
    # The first event of the generated path receives the undefined integer.
    jq -jc '.[1] as $rows | $rows[0][0][0][1][0][1][0][3] as $value
        | "],[["+($rows|map(if type=="string" then "[false]" else "[true,0]" end)|join(","))
        +"],{\"dst\":"+($value|tojson)+"}],["' "$work/states"
    admitted -nofold
    printf ,
    admitted ''
    printf ,
    admitted -nofold
    printf ,
    if refuses probe -nofold 2; then printf true; else printf false; fi
    printf ,
    admitted ''
    printf ']]'
}
