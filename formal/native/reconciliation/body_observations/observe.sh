# shellcheck shell=sh disable=SC2154,SC2034
# Functions of decode_bodies.sh. They read its variables and leave every
# intermediate result in its private directory $work.

# Only the authenticated trajectory text and local handlers enter the replay.
direct_sources() {
    ask "$check" bundle "$1" >"$work/trajectory"
    ask "$carry" handlers "$here" >"$work/handlers"
    ask "$check" extend "$work/trajectory" "$work/handlers" >"$work/all"
    ask "$dispatch" closure SailDirect "$work/all" >"$work/reachable"
    ask "$carry" closure "$work/all" "$work/reachable" "$work/reachable" >"$2"
}

# Authenticate both extensions. Every module must be reached.
assemble() {
    ask "$join" with-bodies "$here" "$1" "$2" >"$work/joined"
    ask "$dispatch" closure BodyTrajectory "$work/joined" >"$work/names"
    ask "$join" complete "$work/joined" "$work/names" 'unused source module' >/dev/null
    ask "$join" with-effects "$here" "$work/joined" "$3" >"$4"
    ask "$dispatch" closure ConditionCoverage "$4" >"$work/names"
    ask "$join" complete "$4" "$work/names" 'unused effect proof' >/dev/null
}

# Both sides of every selected site, from the source and model bytes.
read_programs() {
    ask "$join" extract "$work/found" "$names/targets.json" "$sail" "$work/armv9.c" "$work/spans" >"$work/pairs"
    ask "$join" select "$work/found" "$work/sites" >"$work/request"
    ask "$programs" select "$work/request" >"$work/selected"
    ask "$join" paths "$names/enums.json" "$work/selected" "$work/pairs" >"$work/request"
    ask "$programs" paths "$work/request" >"$work/answers"
    ask "$join" collect "$names/targets.json" "$work/selected" "$work/answers" "$work/pairs" >"$work/request"
    ask "$programs" collect "$work/request" >"$work/collected"
    ask "$join" forms "$work/collected" >"$work/forms"
}

# Interpret the source and C pairs with the arguments of every request.
reached_effects() {
    terms=${EFFECT_TERMS:-$(tool effect_terms)}
    ask "$join" requests "$work/pairs" "$work/collected" >"$work/request"
    execution effects "$work/request" >"$work/effects"
    ask "$join" nodes "$work/effects" >"$work/nodes"
    ask "$terms" observe "$work/nodes" >"$work/patterns"
    ask "$join" observed "$work/effects" "$work/patterns" >/dev/null
    ask "$terms" modules "$work/patterns" "$here/EffectLogic.lean" \
        "$here/effect_terms/Pair.lean.in" >"$work/modules"
}

# ConditionHolds of the Arm base and of the generated model.
condition_observed() {
    condition=${CONDITION_PROGRAMS:-$(tool condition_programs)}
    base=$(dirname "$sail")/v8_base.sail
    "$SAIL_ARGUMENTS" base "$base" >"$work/v8_base.sail" && test -s "$work/v8_base.sail" || fail 'changed Sail base'
    ask "$condition" inputs "$work/v8_base.sail" "$work/armv9.c" >"$work/condition"
    ask "$condition" syntax "$work/condition" "$here/condition_programs/edits.json" >"$work/request"
    ask "$join" forest "$work/request" >"$work/trees"
    ask "$condition" observed "$work/trees" "$here/condition_programs/locals.json" \
        "$here/condition_programs/edits.json" >"$work/observed"
    if test "$controls" = yes; then
        jq -j '.[1]' "$work/condition" >"$work/generated"
        ask condition_declarations "$work/generated" >/dev/null
        n=$(jq length "$here/condition_programs/locals.json")
        echo "Rejected $n changed ConditionHolds local types."
    fi
}
condition_declarations() {
    keep normalized "$condition" c-source "$1" || return $?
    step steps "$join" statements "$work/normalized" || return $?
    "$condition" declarations "$work/steps" "$here/condition_programs/locals.json" || return $?
}

# Regenerate the body and effect modules and the report.
observe() {
    execute=${BODY_EXECUTION:-$(tool body_execution)}
    SAIL_ARGUMENTS=${SAIL_ARGUMENTS:-$(tool sail_arguments)}
    SAIL_SNAPSHOT=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
    hidden=${HIDDEN_SOURCES:-$(tool hidden_sources)}
    CARRY_AUDIT=$carry
    export SAIL_ARGUMENTS SAIL_SNAPSHOT CARRY_AUDIT
    ask "$join" sites "$work/base" >"$work/sites"
    sh "$here/sail_correspondence.sh" --inputs "$sail" "$snapshot" "$work/sites" >"$work/found"
    ask "$join" tables "$work/found" "$work/base" >/dev/null
    "$SAIL_SNAPSHOT" snapshot "$snapshot" "$work" >/dev/null
    gzip -dc "$work/armv9.c.gz" >"$work/model"
    "$SAIL_SNAPSHOT" model "$work/model" "$work" >/dev/null
    rm "$work/model" "$work/armv9.c.gz"
    ask "$hidden" index "$work/armv9.c" >"$work/spans"
    read_programs
    ask "$programs" render "$work/forms" >"$work/rendered"
    sh "$here/carry_body.sh" --modules --sail "$sail" --snapshot "$snapshot" >"$work/adder"
    ask "$join" sources "$here" "$work/rendered" "$work/adder" >"$work/bodies"
    reached_effects
    condition_observed
    ask "$join" effects "$here" "$work/modules" "$work/observed" >"$work/effect-files"
    ask "$join" report "$work/found" "$work/pairs" "$work/collected" "$work/effects" >"$work/evidence"
}
# The report has a published digest. The caller gives the refusal.
reported() {
    test "$(digest "$work/evidence")" = e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de ||
        fail "$1"
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
