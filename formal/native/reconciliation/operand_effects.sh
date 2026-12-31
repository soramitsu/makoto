# Stages that compare access checks and element counts. They run the
# generated C natively. operand_proofs.sh sources this file.

# operand_archive opens the operand report of the packet.
operand_archive() {
    [ -d "$parent/operands" ] ||
        proof_pinned operands "$(option root)/execution-operands" "$operands"
}
site_archive() {
    [ -d "$parent/sites" ] || proof_pinned sites "$(option operands)/sites" "$(pin sites)"
}

# digests_of OUTPUT FILE... records the digest of every body. Each file
# holds an object from names to texts.
digests_of() {
    output=$1
    shift
    proof_archive array "$@" >"$tmp/objects"
    rows "$output" map "$tmp/objects" '["$!object",["$!each",["$!entries","$"],["$/0",["$!digest","$/1"]]]]'
}

counted=$work/counted

# generated_effect NAME CODE PARAMETERS OUTPUT reads the effect of a C
# target. CODE and PARAMETERS are files with one JSON value.
generated_effect() {
    printf '%s' "$1" >"$tmp/key"
    proof_archive array "$2" >"$tmp/quoted"
    text "$tmp/quoted" /0 >"$tmp/helper"
    proof_call "$tmp/tree" helper_syntax "$tmp/key" "$tmp/helper"
    proof_archive array "$3" "$tmp/tree" >"$tmp/pair"
    rows "$tmp/request" one '["$p/0","$p/1/0","$p/1/1","$p/1/2"]' p "$tmp/pair"
    proof_call "$4" vector_reader count-c "$tmp/request"
}
source_effect() {
    proof_archive array "$1" >"$tmp/quoted"
    text "$tmp/quoted" /0 >"$tmp/helper"
    proof_call "$2" vector_reader count-s "$tmp/helper"
}

# count_targets reads the SVE functions that count elements.
count_targets() {
    arm_bodies
    rows "$counted/labels" map "$parent/formals/signatures.json" '["$/0","$/0"]'
    pieces "$counted/code" "$counted/labels"
    rows "$tmp/request" map "$counted/labels" '["$/0","$d/{/0}/4","$c/{/0}"]' \
        d "$arm/declarations.json" c "$counted/code"
    proof_call "$counted/selected" count_sites catalog "$tmp/request"
    mkdir "$counted/targets"
    total=$(proof_archive count "$counted/selected")
    target=0
    while [ "$target" -lt "$total" ]; do
        name=$(text "$counted/selected" "/$target")
        proof_json "$counted/code" "/$name" >"$tmp/target.c"
        proof_json "$arm/declarations.json" "/$name/3" >"$tmp/pattern"
        proof_json "$arm/declarations.json" "/$name/4" >"$tmp/body"
        proof_json "$parent/formals/signatures.json" "/$name/parameters" >"$tmp/parameters"
        proof_json "$parent/formals/signatures.json" "/$name/finite" >"$tmp/finite"
        source_effect "$tmp/body" "$tmp/effect.sail"
        proof_archive strings "$tmp/effect.sail" >"$tmp/effect"
        proof_json "$tmp/effect" /0 >"$tmp/effect.sail"
        generated_effect "$name" "$tmp/target.c" "$tmp/parameters" "$tmp/effect.c"
        printf '"%s"' "$name" >"$tmp/name"
        proof_archive array "$tmp/name" "$tmp/pattern" "$tmp/body" "$tmp/target.c" "$tmp/parameters" \
            "$tmp/finite" "$tmp/effect.sail" "$tmp/effect.c" >"$tmp/request"
        proof_call "$counted/targets/$(printf '%04d' "$target")" count_sites target "$tmp/request"
        target=$((target + 1))
        total=$(proof_archive count "$counted/selected")
    done
    proof_archive array "$counted/targets"/* >"$counted/rows"
    rows "$counted/examples" map "$counted/rows" '["$/source","$d/{/target}/4","$c/{/target}"]' \
        d "$arm/declarations.json" c "$counted/code"
}

# count_helpers OUTPUT SAIL C compares the helpers of both languages.
count_helpers() {
    program "$tmp/pair.sail" "$2" "$counted/names.sail" sail count-prepare
    program "$tmp/pair.c" "$3" "$counted/names.c" c count-prepare
    proof_archive array "$tmp/pair.sail" "$tmp/pair.c" >"$tmp/request"
    proof_call "$1" reply_tables counts "$tmp/request"
}

# changed_effect ROW SOURCE FILE must refuse the changed text of one target.
changed_effect() {
    if [ "$2" = true ]; then source_effect "$3" "$tmp/effect"
    else
        proof_json "$counted/rows" "/$1/parameters" >"$tmp/parameters"
        changed_target=$(text "$counted/rows" "/$1/target")
        generated_effect "$changed_target" "$3" "$tmp/parameters" "$tmp/effect"
        holds 'wrong operation' "[\"\$!equal\",\"\$e/0\",\"\$r/$1/source\"]" e "$tmp/effect" r "$counted/rows"
    fi
}

# count_controls OUTPUT counts the refused changes by label.
count_controls() {
    : >"$tmp/rejected"
    proof_call "$counted/mutations" count_sites mutations "$counted/examples"
    total=$(proof_archive count "$counted/mutations")
    # The unchanged texts of the first target must pass.
    proof_json "$counted/examples" /0/1 >"$tmp/changed.text"
    changed_effect 0 true "$tmp/changed.text"
    proof_json "$counted/examples" /0/2 >"$tmp/changed.text"
    changed_effect 0 false "$tmp/changed.text"
    edit=0
    while [ "$edit" -lt "$total" ]; do
        proof_json "$counted/mutations" "/$edit/3" >"$tmp/changed.text"
        rows "$tmp/side" one "[\"\$!if\",\"\$m/$edit/1\",true,false]" m "$counted/mutations"
        row=$(proof_json "$counted/mutations" "/$edit/0")
        side=$(cat "$tmp/side")
        label=$(text "$counted/mutations" "/$edit/2")
        reject "$label" changed_effect "$row" "$side" "$tmp/changed.text"
        edit=$((edit + 1))
        total=$(proof_archive count "$counted/mutations")
    done
    proof_json "$counts" /controls >"$tmp/edits"
    total=$(proof_archive count "$tmp/edits")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        key=$(text "$tmp/edits" "/$edit/0")
        holds "empty control $key" "[\"\$!all\",[\"\$!has\",\"\$c/$key\",\"\$e/$edit/1\"],
            [\"\$!not\",[\"\$!equal\",\"\$e/$edit/1\",\"\$e/$edit/2\"]]]" c "$counted/c.json" e "$tmp/edits"
        rows "$tmp/change" one "{\"$key\":[\"\$!replace\",\"\$c/$key\",\"\$e/$edit/1\",\"\$e/$edit/2\"]}" \
            c "$counted/c.json" e "$tmp/edits"
        proof_archive overlay "$counted/c.json" "$tmp/change" >"$tmp/changed.c"
        reject "$key" count_helpers "$tmp/changed.reply" "$counted/sail.json" "$tmp/changed.c"
        edit=$((edit + 1))
    done
    proof_archive strings "$tmp/rejected" >"$tmp/lines"
    rows "$1" one '["$!tally",["$!lines","$r/0"]]' r "$tmp/lines"
}

counts=$here/reply_tables/counts.json
trap_count() {
    proof_call "$tmp/traps" count_trials traps "$data/traps.bin"
    echo 65 | cmp -s - "$tmp/traps" || proof_die 'unexpected trap count'
}

effects_stage() {
    mkdir "$counted"
    operand_archive
    site_archive
    formals_parent
    holds 'different model' '["$!equal",["$s/signatures","$s/model"],["$p/formals/report","$p/formals/model"]]' \
        s "$parent/sites/report.json" p "$stages"
    count_targets
    proof_json "$counts" /shared >"$counted/names.sail"
    proof_json "$counts" /fixed >"$counted/fixed"
    rows "$tmp/fixed" map "$counted/fixed" '"$/0"'
    rows "$counted/names.c" one '["$!chain","$s","$f"]' s "$counted/names.sail" f "$tmp/fixed"
    proof_archive array "$counted/names.c" "$counted/fixed" >"$tmp/request"
    proof_call "$counted/sail.json" reply_tables count-source "$tmp/request" "$arm/text"
    rows "$tmp/labels" map "$counted/names.c" '["$",["$!text","z","$"]]'
    pieces "$counted/c.json" "$tmp/labels"
    cmp -s "$parent/operands/ExecutionRows.lean" "$parent/sites/ExecutionRows.lean" &&
        cmp -s "$parent/operands/ExecutionOperands.lean" "$parent/sites/ExecutionOperands.lean" ||
        proof_die 'wrong operands'
    proof_archive array "$counted/rows" "$parent/operands/positions.json" "$parent/formals/sites.json" \
        "$parent/sites/labels.json" "$parent/sites/sites.json" >"$tmp/request"
    proof_call "$counted/calls" count_sites bindings "$tmp/request"
    model_interface "$tmp/layout"
    trials=$here/count_trials
    proof_archive array "$counted/rows" "$counted/calls" >"$tmp/request"
    proof_call "$data/effects.c" count_trials harness "$tmp/request" "$arm/model.c" "$tmp/layout" \
        "$trials/ABI.c.in" "$trials/PRE.c.in" "$trials/POST.c.in" "$trials/TRAPS.c.in"
    count_helpers "$tmp/compared" "$counted/sail.json" "$counted/c.json"
    proof_json "$tmp/compared" /0 >"$counted/banks"
    proof_json "$tmp/compared" /1 >"$counted/stats"
    count_controls "$counted/edits"
    holds 'different controls or helper coverage' '["$!equal",[["$!sum",["$!values","$e"]],"$s/lanes","$s/flags"],
        [281,1860,214]]' e "$counted/edits" s "$counted/stats"
    # The first line gives the size of the input and the result counts.
    proof_archive array "$counted/rows" "$counted/banks" >"$tmp/request"
    proof_call "$tmp/cases" count_trials cases "$tmp/request"
    proof_split "$tmp/cases" "$tmp/header" "$tmp/outcomes"
    size=$(proof_json "$tmp/header" /0)
    [ "$size" -gt 0 ] && [ "$size" -lt "$(wc -c <"$tmp/outcomes")" ] || proof_die 'trial split'
    head -c "$size" "$tmp/outcomes" >"$counted/inputs"
    tail -c "+$((size + 1))" "$tmp/outcomes" >"$counted/expected"
    rows "$tmp/request" one '["$r/*/source","$h/1"]' r "$counted/rows" h "$tmp/header"
    proof_call "$counted/groups" count_sites groups "$tmp/request"
    runtime_digest "$work/runtime"
    from=operands
    modules_of ExecutionOperands ExecutionRows
    cp "$here/InnerEffects.lean" "$here/InnerArguments.lean" "$data/"
    proof_archive compact "$counted/calls" >"$data/calls.json"
    proof_archive compact "$counted/banks" >"$data/counts.json"
    proof_archive array "$data/calls.json" "$data/counts.json" >"$tmp/request"
    proof_call "$data/InnerRows.lean" count_chain effects "$tmp/request" "$here/count_chain/InnerRows.lean.in"
    if given archive; then
        limit=16777216
        native_trial "$data/effects.c" "$data/observed.bin"
        proof_archive read "$(option archive)/traps.bin" 1048576 >"$data/traps.bin" || exit 1
    else
        trial "$data/effects.c" "$tmp/native" "$counted/inputs"
        head -c 21840 "$tmp/native" >"$data/traps.bin"
        tail -c +21841 "$tmp/native" >"$data/observed.bin"
    fi
    rows "$tmp/targets" map "$counted/rows" '"$/target"'
    table targets "$tmp/targets"
    table rows "$counted/rows"
    digests_of "$tmp/bodies" "$counted/sail.json" "$counted/c.json"
    rows "$tmp/summary" one '{"model":"$p/formals/model","object":"$b/object","signatures":"$p/formals/report",
        "operands":"$p/operands/report","sites":"$p/sites/report","runtime":"$t","targets":"$r/#",
        "calls":"$c/#","programs":["$!size",["$!runs",["$!sort","$c/*/4"]]],"modes":["$!tally","$r/*/source"],
        "native":"$g","inputs":"$i","disabled":64,"syndrome":"0x66000000","executable":"$x",
        "controls":"$e","helper_stats":"$s","bodies":"$d"}' p "$stages" b "$boot" t "$work/runtime" \
        r "$counted/rows" c "$counted/calls" g "$counted/groups" i "$(quoted_digest "$counted/inputs")" \
        x "$work/executable" e "$counted/edits" s "$counted/stats" d "$tmp/bodies"
    [ "$(wc -c <"$counted/expected")" -eq 8110080 ] || proof_die 'different native observations'
    trapped=yes
    expected=$counted/expected
    mismatch='different native observations'
    report pretty validated audited 1 129 'different number of dependencies' <"$tmp/summary"
    echo 'Checked 64 SVE count targets at 176 sites, 89600 native results,' \
        "64 disabled comparisons, 281 controls and 129 proof dependencies. $(pin effects)"
}

access=$work/access
enable_exits='"AArch64_TakeException","AArch64_TakeExceptionInDebugState","EndOfInstruction"'

# enable_transfers OUTPUT SAIL C compares how each exception ends.
enable_transfers() {
    rows "$tmp/exit.bodies" map "$access/exits" '"$c/{}"' c "$3"
    grammars "$tmp/exit.trees" "$access/exits" "$tmp/exit.bodies" c
    rows "$tmp/request" map "$access/exits" '["$s/{}","$t/{@}/2"]' s "$2" t "$tmp/exit.trees"
    proof_call "$1" enable_boundary exits "$tmp/request"
}

# enable_programs OUTPUT SAIL C CASES evaluates the access checks.
enable_programs() {
    rows "$tmp/check.sail" map "$access/helpers" '"$s/{}"' s "$2"
    rows "$tmp/check.c" map "$access/helpers" '"$c/{}"' c "$3"
    grammar=enable-s
    grammars "$tmp/left" "$access/helpers" "$tmp/check.sail" sail
    grammar=
    grammars "$tmp/right" "$access/helpers" "$tmp/check.c" c
    rows "$tmp/left.programs" map "$access/helpers" '["$",["$t/{@}/1","$t/{@}/2"]]' t "$tmp/left"
    rows "$tmp/right.programs" map "$access/helpers" '["$",["$t/{@}/1/*/1","$t/{@}/2"]]' t "$tmp/right"
    proof_call "$1" enable_decisions "$here/enable_matrix/fields.json" "$4" "$tmp/left.programs" \
        "$tmp/right.programs"
}

# changed_access COMMAND SIDE KEY TEXT runs a comparison with one change.
changed_access() {
    proof_archive object "$3" "$4" >"$tmp/change"
    cp "$access/sail.json" "$tmp/changed.sail"
    cp "$access/c.json" "$tmp/changed.c"
    if [ "$2" = Sail ]; then language=sail; else language=c; fi
    proof_archive overlay "$access/$language.json" "$tmp/change" >"$tmp/changed.$language"
    "$1" "$tmp/changed.reply" "$tmp/changed.sail" "$tmp/changed.c" "$tmp/none"
}

# access_controls EDITS COMMAND makes every edit [language, name, before,
# after] and requires a refusal. An edit of an exit goes to
# enable_transfers.
access_controls() {
    echo '[]' >"$tmp/none"
    # The unchanged texts must pass the comparisons that refuse the edits.
    "$2" "$tmp/changed.reply" "$access/sail.json" "$access/c.json" "$tmp/none"
    [ "$2" != enable_programs ] ||
        enable_transfers "$tmp/changed.reply" "$access/sail.json" "$access/c.json"
    total=$(proof_archive count "$1")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        side=$(text "$1" "/$edit/0")
        key=$(text "$1" "/$edit/1")
        if [ "$side" = Sail ]; then language=sail; else language=c; fi
        unused="unused mutation $key"
        [ "$2" != system_rules ] || unused="unused edit $(text "$1" "/$edit/2")"
        holds "$unused" "[\"\$!has\",\"\$t/$key\",\"\$e/$edit/2\"]" t "$access/$language.json" e "$1"
        rows "$tmp/edited" one "[\"\$!replace-all\",\"\$t/$key\",\"\$e/$edit/2\",\"\$e/$edit/3\"]" \
            t "$access/$language.json" e "$1"
        check=$2
        case ",$enable_exits," in *",\"$key\","*) [ "$2" != enable_programs ] || check=enable_transfers ;; esac
        proof_attempt changed_access "$check" "$side" "$key" "$tmp/edited"
        [ "$status" != 0 ] || proof_die "accepted $key $(text "$1" "/$edit/2")"
        edit=$((edit + 1))
        total=$(proof_archive count "$1")
    done
}

enable_stage() {
    mkdir "$access"
    proof_pinned effects "$(option effects)" "$(pin effects)"
    holds 'effects profile' '["$!equal",["$e/model","$e/operands","$e/sites"],
        ["$p/formals/model","$p/operands/report","$p/sites/report"]]' e "$parent/effects/report.json" p "$stages"
    operand_archive
    site_archive
    for name in ExecutionRows ExecutionOperands; do
        cmp -s "$parent/operands/$name.lean" "$parent/sites/$name.lean" &&
            cmp -s "$parent/operands/$name.lean" "$parent/effects/$name.lean" ||
            proof_die 'different operand sources'
    done
    proof_call "$tmp/located" enable_decisions --sites "$parent/sites/labels.json" \
        "$parent/effects/calls.json" "$parent/effects/targets.json"
    arm_inputs
    arm_model
    proof_json "$work/plan.json" /helpers >"$access/helpers"
    printf '["EndOfInstruction","AArch64_TakeExceptionInDebugState","AArch64_TakeException"]' >"$access/exits"
    printf '["EDSCR_read","ThisInstrAddr","ExceptionSyndrome"]' >"$access/reads"
    rows "$tmp/names" one "[\"\$!chain\",\"\$h\",[$enable_exits],\"\$r\"]" h "$access/helpers" r "$access/reads"
    rows "$tmp/labels" map "$tmp/names" '["$",["$!text","z","$"]]'
    pieces "$access/c.json" "$tmp/labels"
    rows "$tmp/registers" map "$here/enable_matrix/fields.json" '["$/0","$/1"]'
    rows "$tmp/fields" one '["$!flatten",["$!each","$f",["$!each",["$!entries","$/1"],
        ["$^/0","$/0","$/1/0","$/1/1"]]]]' f "$tmp/registers"
    rows "$tmp/labels" map "$tmp/fields" '[["$!text","$/0"," ","$/1"],["$!text","z_get_","$/0","_Type_","$/1"]]'
    pieces "$tmp/getters" "$tmp/labels"
    rows "$tmp/request" one '["$n",["$!each","$f",["$!chain","$",["$g/{l/{@}/0}"]]]]' n "$tmp/names" \
        f "$tmp/fields" l "$tmp/labels" g "$tmp/getters"
    proof_call "$tmp/projected" enable_boundary project "$tmp/request" "$arm/text" \
        "$here/enable_boundary/getter.c.in"
    proof_json "$tmp/projected" /0 >"$access/sail.json"
    proof_json "$tmp/projected" /1 >"$tmp/used"
    model_interface "$tmp/layout"
    matrix=$here/enable_matrix
    proof_call "$data/el3.c" enable_matrix harness "$arm/model.c" "$here/count_trials/ABI.c.in" \
        "$tmp/layout" "$matrix/el3.c.in"
    rows "$tmp/pair" one '["$r/0","$r/1"]' r "$access/reads"
    rows "$tmp/bodies" map "$tmp/pair" '"$c/{}"' c "$access/c.json"
    grammars "$tmp/reads" "$tmp/pair" "$tmp/bodies" c
    rows "$tmp/request" one '["$s/EDSCR_read","$s/ThisInstrAddr","$s/ExceptionSyndrome","$c/EDSCR_read",
        "$c/ExceptionSyndrome","$t/0","$t/1"]' s "$access/sail.json" c "$access/c.json" t "$tmp/reads"
    proof_call "$tmp/boundary" enable_boundary boundary "$tmp/request"
    enable_transfers "$access/transfers" "$access/sail.json" "$access/c.json"
    proof_call "$tmp/cases" enable_matrix cases
    enable_programs "$access/graph" "$access/sail.json" "$access/c.json" "$tmp/cases"
    rows "$access/counts" one '["$!object",["$!each",["$!entries","$g/0/1"],["$/0","$/1/1"]]]' g "$access/graph"
    rows "$access/roots" one '["$!object",["$!each",["$!entries","$g/0/1"],
        ["$/0",["$/1/0","$g/1/1/{/0}/0"]]]]' g "$access/graph"
    holds 'wrong path domain' '["$!equal",["$g/0/0/#",["$!sum",["$!values","$c"]],"$c/CheckSVEEnabled"],
        [173,2146,1871]]' g "$access/graph" c "$access/counts"
    rows "$tmp/request" one '"$g/0/2"' g "$access/graph"
    proof_call "$access/expected" enable_matrix observations "$tmp/request"
    rows "$tmp/request" one '[["$g/0/0","$g/1/0"],"$r","$f"]' g "$access/graph" r "$access/roots" \
        f "$matrix/fields.json"
    proof_call "$tmp/EnableRows.lean" enable_matrix table "$tmp/request" "$matrix/selectors.json" \
        "$matrix/EnableRows.lean.in"
    [ "$(proof_archive count "$tmp/used")" = 17 ] || proof_die 'field count'
    proof_json "$work/plan.json" /controls >"$access/edits"
    access_controls "$access/edits" enable_programs
    shared effects 'conflicting module'
    cp "$here/InnerEnable.lean" "$data/"
    cp "$tmp/EnableRows.lean" "$data/"
    cp "$parent/effects/targets.json" "$parent/effects/calls.json" "$data/"
    if given archive; then
        proof_recorded "$(option archive)" "$(plan report)"
        proof_json "$tmp/recorded" /executable >"$work/executable"
        proof_archive read "$(option archive)/el3.bin" 1048576 >"$data/el3.bin" || exit 1
    else trial "$data/el3.c" "$data/el3.bin"
    fi
    rows "$tmp/graph" one '["$g/0/0","$r"]' g "$access/graph" r "$access/roots"
    table graph "$tmp/graph"
    table fields "$tmp/used"
    runtime_digest "$work/runtime"
    digests_of "$tmp/bodies" "$access/sail.json" "$access/c.json"
    rows "$tmp/summary" one '{"effects":"$p/effects/report","sites":"$p/sites/report","model":"$p/formals/model",
        "object":"$b/object","executable":"$x","runtime":"$t","targets":64,"calls":176,"el3":24,
        "paths":"$c","nodes":"$g/0/0/#","exits":"$e","controls":"$m","bodies":"$d"}' p "$stages" b "$boot" \
        x "$work/executable" t "$work/runtime" c "$access/counts" g "$access/graph" e "$access/transfers" \
        m "$access/edits" d "$tmp/bodies"
    [ "$(wc -c <"$access/expected")" -eq 768 ] || proof_die 'EL3 outcomes'
    observed=el3.bin
    expected=$access/expected
    mismatch='EL3 outcomes'
    report pretty validated audited 1 138 'proof inventory' <"$tmp/summary"
    echo "Checked 2146 demand paths, 24 EL3 outcomes, 15 controls and 138 proof dependencies. $(pin enable)"
}

# system_rules OUTPUT SAIL C compares the register access checks.
system_rules() {
    rows "$tmp/bodies" one '["$c/AArch64_CheckSystemAccess","$c/CheckTransactionalSystemAccess",
        "$c/BranchTargetCheck"]' c "$3"
    text "$tmp/bodies" /0 >"$tmp/gate"
    same_text "$here/system_access/gate.c.in" "$tmp/gate"
    printf '["CheckTransactionalSystemAccess","BranchTargetCheck"]' >"$tmp/pair"
    rows "$tmp/checks" one '["$!rest","$b",1]' b "$tmp/bodies"
    grammars "$tmp/checked" "$tmp/pair" "$tmp/checks" c
    proof_json "$tmp/checked" /0 >"$tmp/access.tree"
    proof_json "$tmp/checked" /1 >"$tmp/branch.tree"
    proof_call "$1" system_access inspect "$2" "$3" "$tmp/access.tree" "$tmp/branch.tree" \
        "$here/system_access/profile.json" "$here/system_access/gate.sail"
}

system_stage() {
    mkdir "$access"
    profile=$here/system_access/profile.json
    proof_pinned requests "$(option requests)" "$(pin requests)"
    arm_inputs
    arm_model
    proof_json "$profile" /names >"$tmp/names"
    rows "$tmp/all" one '["$!chain","$n",["ImpDefBool"]]' n "$tmp/names"
    proof_archive lines "$tmp/all" >"$tmp/wanted"
    set --
    while read -r name; do
        printf '%s' "$name" >"$tmp/key"
        proof_call "$tmp/function.$name" flag_group first "$arm/text" "$tmp/key"
        set -- "$@" "$tmp/function.$name"
    done <"$tmp/wanted"
    proof_archive strings "$@" >"$tmp/functions.sail"
    rows "$access/sail.json" one '["$!object",["$!each","$n",["$","$f/{@}"]]]' n "$tmp/names" \
        f "$tmp/functions.sail"
    rows "$tmp/labels" map "$tmp/names" '["$",["$!text","z","$"]]'
    pieces "$access/c.json" "$tmp/labels"
    printf '[["choice","zImpDefBool"],["text","z__IMPDEF_boolean"]]' >"$tmp/labels"
    pieces "$tmp/choice" "$tmp/labels"
    rows "$tmp/request" one '["$f/{n/#}","$c/choice","$c/text"]' f "$tmp/functions.sail" n "$tmp/names" \
        c "$tmp/choice"
    proof_call "$access/keys" system_access keys "$tmp/request"
    system_rules "$access/table" "$access/sail.json" "$access/c.json"
    proof_json "$profile" /controls >"$access/edits"
    access_controls "$access/edits" system_rules
    text "$access/sail.json" /CheckTransactionalSystemAccess >"$access/source"
    proof_call "$tmp/matrix" system_access matrix "$access/source"
    proof_split "$tmp/matrix" "$access/classes" "$tmp/outcomes"
    head -c 131072 "$tmp/outcomes" >"$data/skip.bin"
    tail -c +131073 "$tmp/outcomes" >"$access/expected"
    model_interface "$tmp/layout"
    proof_call "$data/driver.c" system_access driver "$arm/model.c" "$here/count_trials/ABI.c.in" \
        "$tmp/layout" "$here/system_access/driver.c.in"
    if given archive; then
        proof_recorded "$(option archive)" "$(plan report)"
        proof_json "$tmp/recorded" /executable >"$work/executable"
        proof_archive read "$(option archive)/observed.bin" 2097152 >"$data/observed.bin" || exit 1
    else trial "$data/driver.c" "$data/observed.bin" "$data/skip.bin"
    fi
    [ "$(wc -c <"$data/observed.bin")" -eq 1015808 ] && cmp -s "$access/expected" "$data/observed.bin" ||
        proof_die 'native permission outcomes'
    shared requests 'conflicting module'
    cp "$here/InnerSystem.lean" "$data/"
    proof_call "$tmp/SystemRows.lean" system_access lean "$access/source" "$here/system_access/SystemRows.lean.in"
    cp "$tmp/SystemRows.lean" "$data/"
    table rules "$access/table"
    digests_of "$tmp/bodies" "$access/sail.json" "$access/c.json"
    rows "$tmp/summary" one '{"requests":"$p/requests/report","model":"$p/formals/model","object":"$b/object",
        "executable":"$x","controls":"$e","strings":"$k","classes":"$c","native":1015808,"bodies":"$d"}' \
        p "$stages" b "$boot" x "$work/executable" e "$access/edits" k "$access/keys" c "$access/classes" \
        d "$tmp/bodies"
    rows "$tmp/shown" python "$access/classes"
    printf '%s %s %s 1015808 %s\n' "$(cat "$tmp/shown")" "$(cat "$access/keys")" \
        "$(proof_archive count "$access/edits")" "$(tr -d '"' <"$work/executable")"
    # The false claims belong to the profile of the reader.
    rows "$tmp/claims" one '{"imports":"$p/imports","negative":"$p/negative"}' p "$profile"
    proof_archive overlay "$work/plan.json" "$tmp/claims" >"$tmp/plan"
    cp "$tmp/plan" "$work/plan.json"
    seal 1 '' <"$tmp/summary"
}

# constrained PACKET ARM DIRECTORY derives the C model in which every
# unpredictable choice has a rule. The build host keeps its own private
# directory, so it runs in a subshell.
constrained() {
    (
        # shellcheck source=integrated_host.sh
        . "$here/integrated_host.sh"
        joint_stage policy "$1" "$2" "$3"
        finished=yes
    )
}

# The lookup proof is repeated with the replies that the policy chooses.
policy_stage() {
    proof_pinned lookup "$(option effects)/lookup" "$(pin lookup)"
    set -- "$parent/lookup"/*.lean
    [ $# = 89 ] || proof_die 'lookup modules'
    mkdir "$work/policy"
    constrained "$(option packet)" "$(option arm)" "$work/policy"
    printf '["Constraint"]' >"$tmp/request"
    proof_call "$tmp/values" execution_abi enums "$tmp/request" "$work/policy/source.sail" \
        "$work/policy/armv9.c"
    profile=$here/constraint_guards/profile.json
    rows "$tmp/choices" one '{"values":"$v/Constraint","rules":"$r","fallback":"$p/fallback"}' \
        v "$tmp/values" r "$work/policy/rules.json" p "$profile"
    proof_call "$tmp/output" binding_tables policy "$tmp/choices" "$parent/lookup/ObservationRows.lean" \
        "$parent/lookup/ExecutionRepliesRows.lean" "$here/binding_tables/choice.json"
    proof_split "$tmp/output" "$tmp/replies" "$tmp/sized"
    proof_split "$tmp/sized" "$tmp/size" "$tmp/bodies"
    size=$(cat "$tmp/size")
    shared lookup 'conflicting module'
    head -c "$size" "$tmp/bodies" >"$data/ObservationRows.lean"
    tail -c "+$((size + 1))" "$tmp/bodies" >"$data/ExecutionRepliesRows.lean"
    proof_json "$work/plan.json" /local >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do cp "$here/$name.lean" "$data/"; done <"$tmp/names"
    table replies "$tmp/replies"
    set -- "$data"/*.lean
    seal 1 '' <<EOF
{"parent":"$(pin lookup)","policy":"$(proof_value "$profile" /report)","decoders":3909,
"calls":11235,"targets":2573,"modules":$#}
EOF
}

# fetch_route OUTPUT compares the fetch and dispatch trees of both
# languages and resolves the arguments of the T16 execution.
fetch_route() {
    modes=$here/primitive_sites/modes.json
    printf '[["mode","zUsingAArch32"],["old","zHaveAArch64"]]' >"$tmp/labels"
    pieces "$tmp/modes" "$tmp/labels"
    text "$modes" /2 >"$tmp/expected"
    text "$tmp/modes" /mode >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
    text "$tmp/modes" /old >"$tmp/actual"
    proof_call "$tmp/wide" register_paths a64 "$here/register_paths/modes.json" "$tmp/actual"
    proof_json "$modes" /3 >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    rm -rf "$tmp/wrappers"
    mkdir "$tmp/wrappers"
    while read -r name; do
        proof_call "$tmp/wrappers/$name" step_control source "$arm/src/fetch.sail" "$name"
        set -- "$@" "$tmp/wrappers/$name"
    done <"$tmp/names"
    projection=$1
    shift
    proof_archive strings "$@" >"$tmp/fetch"
    rows "$tmp/labels" one '["$!each","$n",["$",["$!text","z","$"]]]' n "$tmp/names.json"
    pieces "$tmp/fragments" "$tmp/labels"
    rows "$tmp/request" one '["$!each","$n",["lower","sail","$","$f/{@}"]]' n "$tmp/names.json" f "$tmp/fetch"
    proof_call "$tmp/tree.sail" step_control batch "$tmp/request"
    rows "$tmp/request" one '["$!each","$m/3",["lower","live","$","$c/{}"]]' m "$modes" c "$tmp/fragments"
    proof_call "$tmp/tree.c" step_control batch "$tmp/request"
    # Report the first refusal, Sail before C for each name.
    rows "$tmp/refused" one '["$!where",["$!flatten",["$!each","$s",["$","$c/{@}"]]],
        ["$!not",["$!equal","$/0",true]]]' s "$tmp/tree.sail" c "$tmp/tree.c"
    [ "$(proof_archive count "$tmp/refused")" = 0 ] || proof_die "$(proof_value "$tmp/refused" /0/1)"
    # The first name is the dispatch wrapper, whose links go to T16.
    for side in sail c; do
        proof_json "$tmp/tree.$side" /0/1/0 >"$tmp/tree"
        proof_call "$tmp/links.$side" thumb_predicates links "$tmp/tree"
    done
    rows "$tmp/request" one '[["$!rest",["$!each","$m/3",["$","$s/{@}/1/0","$c/{@}/1/0"]],1],["$a","$b"]]' \
        m "$modes" s "$tmp/tree.sail" c "$tmp/tree.c" a "$tmp/links.sail" b "$tmp/links.c"
    proof_call "$projection" primitive_sites route "$tmp/request" "$arm/src/v8_base.sail" "$modes"
}

# primitive_stage finds the scans and IT reads that the earlier families
# left to the fetch route.
primitive_stage() {
    parts='paths:events guarded:guards builtin:covered replies:covered'
    for part in $parts; do
        name=${part%%:*}
        digest=$(pin "$name")
        [ "$name" != replies ] || digest=$(pin availability)
        proof_pinned "$name" "$(option "$name")" "$digest"
    done
    for module in "$parent/replies"/*.lean; do cp "$module" "$data/"; done
    for name in paths guarded builtin; do held "$name" parent; done
    proof_pinned trials "$(option operands)/trials" "$(pin trials)"
    scalar_answers "$work/expected" "$tmp/ScalarTrialAnswers.lean"
    proof_call "$tmp/same" operand_trials compare "$parent/trials/observed.bin" "$work/expected"
    cmp -s "$tmp/ScalarTrialAnswers.lean" "$parent/trials/ScalarTrialAnswers.lean" || proof_die 'scan proof'
    proof_json "$stages" /trials/local >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/scan.names"
    while read -r name; do
        cmp -s "$here/$name.lean" "$parent/trials/$name.lean" || proof_die 'scan proof'
    done <"$tmp/scan.names"
    shared trials 'scan proof'
    arm_inputs
    scalar_harness "$tmp/harness" "$tmp/bodies"
    cmp -s "$tmp/harness" "$parent/trials/scalar.c" || proof_die 'trial harness'
    holds 'trial harness' '["$!equal","$t/bodies","$b"]' t "$parent/trials/report.json" b "$tmp/bodies"
    dispatch_parent
    arm_bodies
    fetch_route "$tmp/projection"
    rows "$tmp/request" one '["$p",["$g","$b","$r"],["$!keys","$e"]]' p "$parent/replies/partition.json" \
        g "$parent/guarded/guards.json" b "$parent/builtin/covered.json" r "$parent/replies/covered.json" \
        e "$parent/paths/events.json"
    proof_call "$tmp/selected" primitive_sites tickets "$tmp/request"
    rows "$tmp/labels" map "$tmp/selected" '[["$!text","$@"],["$!text","$/1"]]'
    pieces "$tmp/fragments" "$tmp/labels"
    rows "$tmp/facts" map "$tmp/selected" '["$d/{/1}/group","$d/{/1}/tag","$b/{/1}/0","$b/{/1}/1/{/2}",
        "$b/{/1}/2","$c/{@}",["$!parameters","$/1","$c/{@}"],"$d/{/1}/slices","$e/{/1}/2"]' \
        d "$parent/dispatch/bindings.json" b "$arm/callers.json" c "$tmp/fragments" e "$parent/paths/events.json"
    row=0
    total=$(proof_archive count "$tmp/selected")
    while [ "$row" -lt "$total" ]; do
        if [ "$(text "$tmp/selected" "/$row/6")" = imm5 ]; then
            proof_json "$tmp/facts" "/$row/4" >"$tmp/scan.sail"
            proof_json "$tmp/facts" "/$row/5" >"$tmp/scan.c"
            scalar_guard imm5 "$tmp/scan.sail" "$tmp/scan.c" false "$tmp/scan"
        fi
        row=$((row + 1))
    done
    proof_archive array "$tmp/selected" "$tmp/facts" >"$tmp/request"
    proof_call "$tmp/output" primitive_sites bind "$tmp/request" "$here/primitive_sites/InnerPrimitiveRows.lean.in"
    proof_split "$tmp/output" "$tmp/groups" "$data/InnerPrimitiveRows.lean"
    cp "$here/InnerPrimitive.lean" "$data/"
    table selected "$tmp/selected"
    table groups "$tmp/groups"
    table route "$tmp/projection"
    project tally "$tmp/kinds" "$tmp/selected" last
    seal 1 '' <<EOF
{"model":"$model","parents":{"replies":"$(pin availability)","paths":"$(pin paths)",
"trials":"$(pin trials)","guarded":"$(pin guarded)","builtin":"$(pin builtin)"},
"dispatch":"$(proof_value "$stages" /formals/dispatch)","decoders":$(proof_archive count "$tmp/groups"),
"sites":$(cat "$tmp/kinds"),"trials":$(cat "$tmp/bodies")}
EOF
    echo 'Verified 12 low scans and 24 IT operands under T16 fetch provenance.'
}
