# Stages that compare the values computed for the operands.
# operand_proofs.sh sources this file after operand_tables.sh.

# grammars OUTPUT NAMES BODIES sail|c parses helper bodies. `grammar` may
# name another Sail reader. A body that was read before is not read again.
grammars() {
    parsed=$work/trees.${grammar:-helper-s}
    mkdir -p "$parsed"
    rows "$tmp/tree.names" lines "$2" '"$"'
    rows "$tmp/tree.bodies" lines "$3" '"$"'
    : >"$tmp/tree.files"
    while IFS= read -r name <&3 && IFS= read -r body <&4; do
        name=${name#\"}
        name=${name%\"}
        known=
        [ ! -e "$parsed/$4.$name.text" ] || read -r known <"$parsed/$4.$name.text"
        if [ "$known" != "$body" ]; then
            printf '[%s]' "$body" >"$tmp/quoted"
            text "$tmp/quoted" /0 >"$tmp/helper"
            if [ "$4" = c ]; then printf 'z%s' "$name" >"$tmp/key"; else printf ':%s' "${grammar:-helper-s}" >"$tmp/key"; fi
            proof_call "$tmp/tree" helper_syntax "$tmp/key" "$tmp/helper"
            if [ "$4" != c ]; then
                named=$(text "$tmp/tree" /0)
                [ "$named" = "$name" ] || proof_die "wrong source $name"
            fi
            if [ -z "$known" ]; then
                mv "$tmp/tree" "$parsed/$4.$name.tree"
                printf '%s\n' "$body" >"$parsed/$4.$name.text"
                echo "$parsed/$4.$name.tree" >>"$tmp/tree.files"
            else
                mv "$tmp/tree" "$tmp/changed.$name"
                echo "$tmp/changed.$name" >>"$tmp/tree.files"
            fi
        else echo "$parsed/$4.$name.tree" >>"$tmp/tree.files"
        fi
    done 3<"$tmp/tree.names" 4<"$tmp/tree.bodies"
    {
        printf '['
        separator=
        while read -r file; do
            printf '%s' "$separator"
            cat "$file"
            separator=,
        done <"$tmp/tree.files"
        printf ']'
    } >"$1"
    same_count "$1" "$2" 'missing helper body'
}

# trees OUTPUT NAMES BODIES sail|c gives [name, parameters, body, pointer].
# A C helper that returns its value through a pointer records its name.
trees() {
    grammars "$tmp/trees.json" "$2" "$3" "$4"
    if [ "$4" = c ]; then
        holds 'missing result pointer' '["$!every","$t",["$!any",["$!not",["$!equal","$/0","void"]],
            ["$!all",["$!more","$/1/#",0],["$!ends","$/1/0/0","*"]]]]' t "$tmp/trees.json"
        rows "$1" map "$2" '["$!with","$t/{@}",["$!if",["$!equal","$/0","void"],
            ["$^",["$!rest","$/1/*/1",1],"$/2","$/1/0/1"],["$^","$/1/*/1","$/2",null]]]' \
            t "$tmp/trees.json"
    else rows "$1" map "$2" '["$!with","$t/{@}",["$^","$/1","$/2",null]]' t "$tmp/trees.json"
    fi
}

# program OUTPUT TEXTS NAMES sail|c [MODE] parses the helpers named in a
# JSON array. A mode first adapts their texts in reply_tables.
program() {
    if [ -n "${5:-}" ]; then
        if [ "$4" = c ]; then flag=true; else flag=false; fi
        rows "$tmp/request" map "$3" "[\"\$\",\"\$r/{}\",$flag]" r "$2"
        proof_call "$tmp/bodies" reply_tables "$5" "$tmp/request"
        same_count "$tmp/bodies" "$3" 'missing helper body'
    else rows "$tmp/bodies" map "$3" '"$r/{}"' r "$2"
    fi
    trees "$1" "$3" "$tmp/bodies" "$4"
}

programs=$here/reply_tables/programs.json

# reply_program OUTPUT TEXTS sail|c [mask]
reply_program() {
    case $3.${4:-} in
        sail.) select='"$p/both"' ;;
        c.) select='["$!chain","$p/both","$p/extra"]' ;;
        sail.mask) select='["$p/masks/0"]' ;;
        c.mask) select='"$p/masks"' ;;
    esac
    rows "$tmp/helpers.json" one "$select" p "$programs"
    program "$1" "$2" "$tmp/helpers.json" "$3" prepare
}

# reply_inputs reads the reply helpers in both languages into
# $work/replies/{sail,c,enums}.json.
reply_inputs() {
    arm_inputs
    arm_model
    mkdir "$work/replies"
    rows "$tmp/request" one '[["$!chain","$p/both",["DecodeBitMasks"]],"$i"]' p "$programs" \
        i "$here/reply_rows/primitives.json"
    proof_call "$tmp/sources" reply_rows sources "$tmp/request" "$arm/src/v8_base.sail" \
        "$arm/src/stubs.sail" "$arm/text" "$arm/model.c"
    proof_json "$tmp/sources" /0 >"$work/replies/sail.json"
    proof_json "$tmp/sources" /1 >"$work/replies/enums.json"
    rows "$tmp/labels" one '["$!each",["$!set",["$!chain",["$!keys","$s"],"$p/extra","$p/masks",
        ["HighestSetBit"]]],["$",["$!text","z","$"]]]' s "$work/replies/sail.json" p "$programs"
    pieces "$work/replies/c.json" "$tmp/labels"
    scan_template zHighestSetBit "$tmp/expected"
    text "$work/replies/c.json" /HighestSetBit >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
}

# scan_template SYMBOL OUTPUT selects the C body of one bit scan.
scan_template() {
    rows "$tmp/scan" one "[\"\$!where\",\"\$g/helpers\",[\"\$!equal\",\"\$/0\",\"$1\"]]" \
        g "$here/scalar_forms/guards.json"
    text "$tmp/scan" /0/1 >"$2"
}

reply_masks() {
    reply_program "$tmp/mask.sail" "$work/replies/sail.json" sail mask
    reply_program "$tmp/mask.c" "$work/replies/c.json" c mask
    proof_archive array "$tmp/mask.sail" "$tmp/mask.c" >"$tmp/request"
    proof_call "$1" reply_tables masks "$tmp/request"
}

probe() {
    { printf '%s,' "[$1"; cat "$2"; echo ']'; } >"$tmp/probe"
    proof_call "$tmp/probed" reply_tables probe "$tmp/probe"
}
changed_probe() {
    reply_program "$tmp/mutant" "$2" "$3" "$4"
    probe "$1" "$tmp/mutant"
}

# reply_controls OUTPUT changes one helper at a time. The unchanged program
# must pass the same probe.
reply_controls() {
    reply_program "$tmp/base.sail" "$work/replies/sail.json" sail
    reply_program "$tmp/base.c" "$work/replies/c.json" c
    cp "$tmp/mask.sail" "$tmp/base.sail.mask"
    cp "$tmp/mask.c" "$tmp/base.c.mask"
    proof_json "$programs" /controls >"$tmp/rules"
    proof_archive array "$work/replies/sail.json" "$work/replies/c.json" "$tmp/rules" >"$tmp/request"
    proof_call "$tmp/changes" reply_tables mutations "$tmp/request"
    total=$(proof_archive count "$tmp/rules")
    [ "$(proof_archive count "$tmp/changes")" = "$total" ] || proof_die 'missing helper change'
    control=0
    while [ "$control" -lt "$total" ]; do
        if [ "$(proof_json "$tmp/rules" "/$control/1")" = 0 ]; then language=sail; else language=c; fi
        key=$(text "$tmp/rules" "/$control/2")
        if [ "$key" = DecodeBitMasks ]; then kind=mask; else kind=; fi
        probe "$control" "$tmp/base.$language${kind:+.$kind}"
        proof_json "$tmp/changes" "/$control" >"$tmp/change"
        proof_archive object "$key" "$tmp/change" >"$tmp/changed"
        proof_archive overlay "$work/replies/$language.json" "$tmp/changed" >"$tmp/raw"
        proof_attempt changed_probe "$control" "$tmp/raw" "$language" "$kind"
        [ "$status" != 0 ] || proof_die "accepted $(text "$tmp/rules" "/$control/0")"
        control=$((control + 1))
    done
    rows "$1" map "$tmp/rules" '"$/0"'
}

replies_stage() {
    writes=$(pin writes)
    proof_pinned writes "$(option writes)" "$writes"
    write_runtime
    [ "$(proof_value "$parent/writes/report.json" /model)" = "$model" ] &&
        [ "$(proof_value "$parent/writes/report.json" /runtime)" = "$runtime_hash" ] ||
        proof_die 'wrong runtime or repaired C'
    proof_call "$tmp/contracts" write_traces contracts "$parent/writes/traces.json"
    same_count "$tmp/contracts" "$parent/writes/traces.json" 'missing reply inventory'
    rows "$tmp/request" one '["$t","$b",["$!each","$c",["$!sort","$"]],"$p/requests"]' \
        t "$parent/writes/traces.json" b "$parent/writes/bindings.json" c "$tmp/contracts" p "$programs"
    proof_call "$tmp/records" reply_rows sites "$tmp/request"
    reply_inputs
    reply_program "$tmp/bank.sail" "$work/replies/sail.json" sail
    reply_program "$tmp/bank.c" "$work/replies/c.json" c
    proof_archive array "$tmp/bank.sail" "$tmp/bank.c" "$work/replies/enums.json" >"$tmp/request"
    proof_call "$tmp/tables" reply_tables banks "$tmp/request"
    reply_masks "$tmp/masks"
    holds 'mask outcomes changed' \
        '["$!equal","$m/cases",{"pair":23360,"undefined":1216,"assertion":8192}]' m "$tmp/masks"
    reply_controls "$tmp/controls"
    table sites "$tmp/records"
    rows "$tmp/positions" map "$tmp/records" '["$/0","$/1","$/2"]'
    table positions "$tmp/positions"
    rows "$tmp/table" one '{"source":"$t/0","emitted":"$t/1","enums":"$e"}' t "$tmp/tables" \
        e "$work/replies/enums.json"
    table tables "$tmp/table"
    from=writes
    modules_of ExecutionOperands ExecutionWrites ExecutionWritesRows
    cp "$here/ExecutionReplies.lean" "$data/"
    rows "$tmp/request" one '["$t","$r","$e/Constraint/#","$p/requests"]' t "$tmp/tables" \
        r "$tmp/records" e "$work/replies/enums.json" p "$programs"
    proof_call "$data/ExecutionRepliesRows.lean" reply_rows render "$tmp/request" \
        "$here/reply_rows/ExecutionRepliesRows.lean.in"
    open_positions "$tmp/open"
    rows "$tmp/available" one '["$!object",["$!each",["$!where","$o",["$!equal","$/6/0","writes"]],
        [["$!text","$/0"," ","$/1"," ","$/2"],true]]]' o "$tmp/open"
    rows "$tmp/keys" map "$tmp/positions" '["$!text","$/0"," ","$/1"," ","$/2"]'
    holds 'wrong operand parent' '["$!every","$k","$a/{}"]' k "$tmp/keys" a "$tmp/available"
    rows "$tmp/summary" one '{"writes":"$p/writes/report","model":"$v/model","runtime":"$v/runtime",
        "groups":["$!tally","$r/*/4"],"positions":"$r/#",
        "calls":["$!size",["$!set",["$!each","$r",["$!text","$/0"," ","$/1"]]]],
        "decoders":["$!size",["$!set","$r/*/0"]],"controls":"$c","masks":"$m",
        "remaining":["$!minus","$v/helper_values","$r/#"],
        "hashes":["$!object",["$!chain",
            ["$!each",["$!entries","$s"],[["$!text","$/0",".sail"],["$!digest","$/1"]]],
            ["$!each",["$!entries","$g"],[["$!text","$/0",".c"],["$!digest","$/1"]]]]]}' \
        p "$stages" \
        v "$parent/writes/report.json" r "$tmp/records" c "$tmp/controls" m "$tmp/masks" \
        s "$work/replies/sail.json" g "$work/replies/c.json"
    report pretty verified audited 1 <"$tmp/summary"
    echo "Verified helper replies at 550 guarded arguments. $(pin replies)"
}

arithmetic_stage() {
    proof_pinned writes "$(option writes)" "$(pin writes)"
    proof_pinned replies "$(option replies)" "$(pin replies)"
    proof_pinned operands "$(option root)/execution-operands" "$operands"
    runtime "$tmp/functions"
    holds 'wrong arithmetic parents' '["$!all",["$!equal","$r/writes","$p/writes/report"],
        ["$!equal","$w/model","$p/formals/model"],["$!equal","$r/model","$p/formals/model"],
        ["$!equal","$f","$o/runtime"]]' p "$stages" r "$parent/replies/report.json" \
        w "$parent/writes/report.json" f "$tmp/functions" o "$parent/operands/report.json"
    rows "$tmp/request" one '["$t","$v/elisions/*/0"]' t "$parent/writes/traces.json" \
        v "$parent/writes/report.json"
    proof_call "$tmp/expressions" write_traces writes "$tmp/request"
    proof_split "$tmp/expressions" "$tmp/keys" "$tmp/table"
    cmp -s "$tmp/table" "$parent/writes/ExecutionWritesRows.lean" &&
        cmp -s "$tmp/table" "$parent/replies/ExecutionWritesRows.lean" ||
        proof_die 'wrong expression identifiers'
    proof_archive array "$parent/writes/traces.json" "$parent/writes/bindings.json" "$tmp/keys" >"$tmp/request"
    proof_call "$tmp/ranges" write_traces ranges "$tmp/request"
    proof_split "$tmp/ranges" "$tmp/header" "$data/ExecutionWriteArithmeticRows.lean"
    rows "$tmp/ordered" one '["$!sort","$h/2"]' h "$tmp/header"
    rows "$tmp/labels" one '["$!each",["$!set","$o/*/0"],["$","$"]]' o "$tmp/ordered"
    pieces "$tmp/code" "$tmp/labels"
    rows "$tmp/bodies" map "$tmp/ordered" '"$c/{/0}"' c "$tmp/code"
    syntax prepare "$tmp/bodies" "$tmp/prepared"
    rows "$tmp/shifts" map "$tmp/ordered" \
        '["$/0","$/1",["$!with",["$!lines","$p/{@}"],"$/{^/1}"]]' p "$tmp/prepared"
    rows "$tmp/request" one '["$f/functions/shl_int","$s/*/2"]' f "$tmp/functions" s "$tmp/shifts"
    proof_call "$tmp/checked" write_traces range-source "$tmp/request"
    proof_archive tables "$tmp/header" /1 "$data" >/dev/null
    cp "$here/ExecutionWriteArithmetic.lean" "$data/"
    for module in "$parent/replies"/*.lean; do
        [ -e "$data/${module##*/}" ] || cp "$module" "$data/"
    done
    rows "$tmp/summary" one '["$!merge","$h/0",{"model":"$p/formals/model","writes":"$p/writes/report",
        "replies":"$p/replies/report","operands":"$p/operands/report","gmp":"$g",
        "controls":"$p/arithmetic/controls"}]' h "$tmp/header" g "$tmp/shifts" p "$stages"
    report pretty verified audited 1 <"$tmp/summary"
    echo "Checked 4,840 integer writes and all 26 guarded arithmetic terms. $(pin arithmetic)"
}

# scalar_helpers OUTPUT compares the C helpers of the scalar operands with
# their templates and prints the digests of the named ones.
guards=$here/scalar_forms/guards.json
scalar_helpers() {
    arm_inputs
    arm_model
    rows "$tmp/offsets" one '["$!object",["$!each","$g/helpers",["$/0","$s/{/0}"]]]' g "$guards" \
        s "$arm/spans.json"
    proof_call "$tmp/pairs" scalar_forms helpers "$arm/text" "$arm/model.c" "$tmp/offsets" "$guards"
    total=$(proof_archive count "$tmp/pairs")
    pair=0
    while [ "$pair" -lt "$total" ]; do
        scalar_match "$tmp/pairs" "/$pair/1" "/$pair/2" 3
        pair=$((pair + 1))
    done
    rows "$1" one '["$!object",["$!each",["$!where","$p",["$!not",["$!in","$/0",["",null]]]],
        ["$/0",["$!digest","$/2"]]]]' p "$tmp/pairs"
}

# scalar_records reads the authenticated decoders again and compares every
# selected producer. The result is $work/scalar/records.
scalar=$work/scalar
constants=$here/scalar_bindings/constants.json
scalar_records() {
    mkdir "$scalar"
    open_positions "$scalar/open"
    proof_call "$scalar/selected" scalar_bindings select "$scalar/open"
    dispatch_parent
    arm_shapes
    arm_model
    [ -z "${1:-}" ] || "$1" "$scalar/helpers"
    rows "$tmp/labels" map "$scalar/selected" '["$/0","$/0"]'
    pieces "$scalar/code" "$tmp/labels"
    rows "$scalar/originals" map "$scalar/selected" '["$/0","$/1","$b/{/0}/0","$b/{/0}/1","$s/{/0}",
        "$f/{/0}/args","$f/{/0}/slices","$f/{/0}/pattern","$d/{/0}/slices",
        ["$!parameters","$/0","$c/{/0}"],"$g/{b/{/0}/0}/parameters","$b/{/0}/2","$c/{/0}"]' \
        b "$arm/callers.json" s "$parent/formals/sites.json" f "$arm/shapes.json" \
        d "$parent/dispatch/bindings.json" c "$scalar/code" g "$parent/formals/signatures.json"
    total=$(proof_archive count "$scalar/originals")
    start=0
    while [ "$start" -lt "$total" ]; do
        part=$scalar/part.$(printf '%06d' "$start")
        mkdir "$part"
        rows "$part/originals" slice "$scalar/originals" "$start" 48
        rows "$part/bodies" map "$part/originals" '"$/11"'
        operand_rows sail "$part/bodies" "$part/sails"
        rows "$tmp/request" map "$part/originals" '["$!chain","$",["$s/{@}/0"]]' s "$part/sails"
        proof_call "$part/prepared" scalar_bindings prepare "$tmp/request"
        rows "$tmp/request" map "$part/originals" '["$/12","$p/{@}/3"]' p "$part/prepared"
        operand_rows scalar "$tmp/request" "$part/generated"
        rows "$tmp/request" map "$part/prepared" '["$s/{@}","$t/{@}",{},"$/4"]' s "$part/sails" \
            t "$part/generated"
        operand_rows query "$tmp/request" "$part/checked"
        # Keep the first observation before adding the local byte. The
        # native expansion checks its C declaration separately.
        rows "$part/bytes" one '["$!each",["$!where",["$!each","$p",["$@","$/6"]],
            ["$!not",["$!in","$/1",[null,false,0,"",[]]]]],"$/0"]' p "$part/prepared"
        if [ "$(proof_archive count "$part/bytes")" = 0 ]; then echo '{}' >"$part/extra"
        else
            rows "$tmp/request" map "$part/bytes" \
                '["$o/{}/12",["$!merge","$p/{}/3",{"zimm8":8}]]' o "$part/originals" p "$part/prepared"
            operand_rows scalar "$tmp/request" "$tmp/extra"
            rows "$tmp/request" map "$part/bytes" '["$s/{}","$x/{@}",{},"$p/{}/4"]' s "$part/sails" \
                x "$tmp/extra" p "$part/prepared"
            operand_rows query "$tmp/request" "$tmp/traced"
            rows "$part/extra" table "$part/bytes" '[["$!text","$"],["$x/{@}","$t/{@}"]]' \
                x "$tmp/extra" t "$tmp/traced"
        fi
        rows "$tmp/request" map "$part/prepared" '["$","$s/{@}","$t/{@}","$c/{@}",
            ["$!default","$x/{@}/0",null],["$!default","$x/{@}/1",null]]' s "$part/sails" \
            t "$part/generated" c "$part/checked" x "$part/extra"
        proof_call "$part/records" scalar_bindings collect "$tmp/request" "$constants"
        total=$(proof_archive count "$scalar/originals")
        start=$((start + 48))
    done
    rows "$scalar/records" gather "$scalar"/part.*/records
}

scalar_stage() {
    scalar_records scalar_helpers
    proof_archive array "$constants" "$scalar/records" >"$tmp/request"
    proof_call "$tmp/catalog" scalar_forms catalog "$tmp/request"
    proof_split "$tmp/catalog" "$tmp/header" "$data/ScalarCorpus.lean"
    proof_json "$tmp/header" /2 >"$tmp/gates"
    rows "$tmp/sources" map "$tmp/gates" '["$/0","$/1","$b/{/0}/2","$c/{/0}"]' b "$arm/callers.json" \
        c "$scalar/code"
    mkdir "$scalar/guards"
    total=$(proof_archive count "$tmp/sources")
    gate=0
    while [ "$gate" -lt "$total" ]; do
        proof_json "$tmp/sources" "/$gate/2" >"$tmp/guard.sail"
        proof_json "$tmp/sources" "/$gate/3" >"$tmp/guard.c"
        scalar_guard "$(text "$tmp/sources" "/$gate/1")" "$tmp/guard.sail" "$tmp/guard.c" true \
            "$scalar/guards/$(printf '%04d' "$gate")"
        gate=$((gate + 1))
        total=$(proof_archive count "$tmp/sources")
    done
    proof_archive array "$scalar/guards"/* >"$tmp/checked"
    rows "$tmp/guards" table "$tmp/sources" '["$/0","$c/{@}"]' c "$tmp/checked"
    proof_archive tables "$tmp/header" /1 "$data" >/dev/null
    table guards "$tmp/guards"
    runtime "$tmp/functions"
    rows "$tmp/summary" one '["$!merge","$h/0",{"bodies":"$b",
        "mutations":["$!add",["$!add","$s/#","$s/#"],["$!size",["$!keys","$b"]]],
        "model":"$p/formals/model","signatures":"$p/formals/report","operands":"$p/operands/report",
        "dimensions":"$p/dimensions/report","runtime":"$f"}]' h "$tmp/header" b "$scalar/helpers" \
        s "$tmp/sources" p "$stages" f "$tmp/functions"
    local_modules local
    cmp -s "$data/ExecutionOperands.lean" "$parent/operands/ExecutionOperands.lean" ||
        proof_die 'parent module'
    seal 1 '' <"$tmp/summary"
    echo 'Checked 2,666 positions, 201 typed expressions, 576 local selectors and 40 immediate tests.'
}

# write_requests selects the guarded arguments and the local dependencies.
# $audit/rows holds [decoder, call, argument, sail, c, reads, writes, type]
# in order. A local dependency has the argument -1.
audit=$work/audit
write_requests() {
    mkdir "$audit"
    scalar_records
    proof_call "$audit/guarded" scalar_bindings guarded "$scalar/records"
    rows "$audit/scalars" one '["$!group",["$!each",["$!where","$o",["$!equal","$/8","scalar"]],
        ["$/0",["$/1","$/2","$/3","$/6"]]]]' o "$scalar/open"
    rows "$tmp/requests" one '["$!sort",["$!chain",
        ["$!each",["$!where","$o",["$!equal","$/6/0","writes"]],["$/0","$/1","$/2","$/3","$/4","$/6","$/7"]],
        ["$!each","$g",["$/0",0,-1,"$/1","$/2",null,null]]]]' o "$scalar/open" g "$audit/guarded"
    write_feature "$arm/src/impdefs.sail"
    rows "$audit/rows" map "$tmp/requests" '["$!chain","$",["$!if",["$!equal","$/2",-1],[null],
        ["$g/{b/{/0}/0}/parameters/{/2}"]]]' b "$arm/callers.json" g "$parent/formals/signatures.json"
    proof_json "$parent/formals/report.json" /enums >"$tmp/enums"
    proof_call "$tmp/members" write_traces constraints "$arm/src/v8_base.sail" "$arm/model.c"
    proof_archive object Constraint "$tmp/members" >"$tmp/member"
    proof_archive overlay "$tmp/enums" "$tmp/member" >"$audit/enums"
    constructors "$audit/enums" "$audit/tags" 'ambiguous tags'
    rows "$audit/refs" one '["$!group",["$!each","$r",["$/0",["$!rest","$",1]]]]' r "$audit/rows"
    rows "$audit/keys" one '["$!keys","$r"]' r "$audit/refs"
    rows "$tmp/labels" map "$audit/keys" '["$","$"]'
    pieces "$audit/code" "$tmp/labels"
    holds 'changed call' '["$!every","$k",["$!all",["$!equal","$b/{}/0","$s/{}/target"],
        ["$!equal","$b/{}/1",["$!chain","$s/{}/calls/*/0","$s/{}/pruned"]]]]' k "$audit/keys" \
        b "$arm/callers.json" s "$parent/formals/sites.json"
    holds 'decoder fields' '["$!every","$k",["$!all",["$!equal",["$!shape","$f/{}/args"],"$f/{}/pattern"],
        ["$!equal","$d/{}/slices","$f/{}/slices"]]]' k "$audit/keys" f "$arm/shapes.json" \
        d "$parent/dispatch/bindings.json"
    holds 'field order' '["$!every","$k",["$!equal",["$!parameters","$","$c/{}"],
        ["$!join",", ",["$!each",["$!encode","$f/{}/args"],["$!text","uint64_t ","$"]]]]]' \
        k "$audit/keys" c "$audit/code" f "$arm/shapes.json"
    rows "$tmp/emitted" table "$audit/keys" \
        '["$",["$!each",["$!calls","$c/{}"],["$!split",", ","$/2"]]]' c "$audit/code"
    holds 'wrong slot' '["$!every","$r",["$!any",["$!equal","$/2",-1],["$!all",
        ["$!equal","$e/{/0}/{/1}/{/2}","$/4"],["$!equal","$b/{/0}/1/{/1}/{/2}","$/3"]]]]' \
        r "$audit/rows" e "$tmp/emitted" b "$arm/callers.json"
    rows "$audit/samples" map "$audit/keys" \
        '["$b/{}/2","$c/{}",["$!pairs",["$!encode","$f/{}/args"],"$f/{}/slices"]]' \
        b "$arm/callers.json" c "$audit/code" f "$arm/shapes.json"
}

# write_batch DIRECTORY resolves the ordered writes behind each argument of
# several decoders. `keys` and `samples` describe the decoders.
write_batch() {
    batch=$1
    rows "$batch/bodies" map "$batch/samples" '"$/0"'
    rows "$batch/codes" map "$batch/samples" '"$/1"'
    rows "$batch/fields" map "$batch/samples" '"$/2"'
    rows "$batch/refs" map "$batch/keys" '"$r/{}"' r "$audit/refs"
    lexical_contexts "$batch"
    rows "$batch/records" map "$batch/contexts" '["$!chain","$",[["$!each","$r/{@}",["$/2","$/3",
        "$p/{^@}/1/#calls/{/0}/1","$t/{^@}/3/{/0}","$/6"]]]]' r "$batch/refs" p "$batch/paths" \
        t "$batch/targets"
    conditions histories "$batch/records" "$batch/histories" "$audit/tags"
    holds 'missing write history' '["$!every",["$!each","$r",["$/#","$h/{@}/#"]],["$!equal","$/0","$/1"]]' \
        r "$batch/refs" h "$batch/histories"
    # A decoder can contain unsupported expressions in unrelated
    # assignments. A missing tree stays null, so its traversal fails.
    rows "$batch/asked" one '["$!each",["$!where",["$!each","$r",["$@","$/*/1"]],["$!in",-1,"$/1"]],"$/0"]' \
        r "$batch/refs"
    rows "$tmp/request" map "$batch/asked" '["$f/{}","$c",
        ["$!object",["$!each",["$!keys","$s/{}/2"],["$",["$!default","$s/{^}/6/{}",null]]]],
        ["$!object",["$!each",["$!where",["$!entries","$p/{}/1"],["$!not",["$!equal","$/0","#calls"]]],
            ["$/0","$/1/*/1"]]],["$!default","$q/{k/{}}",[]]]' f "$batch/fields" c "$constants" \
        s "$batch/sails" p "$batch/paths" q "$audit/scalars" k "$batch/keys"
    if [ "$(proof_archive count "$batch/asked")" = 0 ]; then echo '[]' >"$tmp/readers"
    else proof_call "$tmp/readers" write_traces consumers "$tmp/request"
    fi
    holds 'extra local reads' '["$!equal","$a/#","$r/#"]' a "$batch/asked" r "$tmp/readers"
    rows "$batch/uses" table "$batch/asked" \
        '[["$!text","$"],["$!group",["$!each","$r/{@}",["$/0",["$!rest","$",1]]]]]' r "$tmp/readers"
    holds 'selector domain' '["$!every",["$!each","$r",["$!equal",
        ["$!set",["$!each",["$!where","$",["$!equal","$/1",-1]],"$/2"]],
        ["$!default",["$!keys","$u/{@}"],[]]]],"$"]' r "$batch/refs" u "$batch/uses"
    rows "$batch/each" one '["$!flatten",["$!each","$r",["$!each","$",["$^@","$@"]]]]' r "$batch/refs"
    holds 'different history' '["$!every","$e",["$!any",["$!equal","$r/{/0}/{/1}/1",-1],
        ["$!equal","$h/{/0}/{/1}/3",["$r/{/0}/{/1}/4","$r/{/0}/{/1}/5"]]]]' e "$batch/each" \
        r "$batch/refs" h "$batch/histories"
    rows "$batch/locals" select "$batch/each" '["$!equal","$r/{/0}/{/1}/1",-1]' r "$batch/refs"
    rows "$tmp/request" map "$batch/locals" '["$r/{/0}/{/1}/2","$r/{/0}/{/1}/3",
        ["$!each","$h/{/0}/{/1}/0",["$/1","$/2"]],["$!default","$u/{/0}/{r/{/0}/{/1}/2}",[]],
        "$c/{/0}/3",["$!default","$c/{/0}/1/ztagchecked/0/*/0",[]]]' r "$batch/refs" \
        h "$batch/histories" u "$batch/uses" c "$batch/flows"
    if [ "$(proof_archive count "$batch/locals")" = 0 ]; then echo '[]' >"$tmp/prefixes"
    else proof_call "$tmp/prefixes" write_traces prefixes "$tmp/request"
    fi
    holds 'extra prefix' '["$!equal","$l/#","$p/#"]' l "$batch/locals" p "$tmp/prefixes"
    rows "$batch/prefixes" map "$batch/locals" '["$k/{/0}","$r/{/0}/{/1}/2","$r/{/0}/{/1}/3",
        "$p/{@}/1","$h/{/0}/{/1}/1/#","$p/{@}/0",["$!default","$u/{/0}/{r/{/0}/{/1}/2}",[]]]' \
        k "$batch/keys" r "$batch/refs" p "$tmp/prefixes" h "$batch/histories" u "$batch/uses"
    rows "$tmp/lengths" table "$batch/locals" '[["$!text","$/0"," ","$/1"],"$p/{@}/1"]' p "$tmp/prefixes"
    # A local value ends where its selector is read.
    rows "$batch/cut" map "$batch/each" '["$!with",["$h/{/0}/{/1}",
        ["$!default",["$!at","$n",["$!text","/","$/0"," ","$/1"]],null]],
        ["$!if",["$!equal","$/1",null],["$/0/0","$/0/1","$/0/2"],
            [["$!first","$/0/0","$/1"],["$!first","$/0/1","$/1"],"$/0/2"]]]' h "$batch/histories" \
        n "$tmp/lengths"
    rows "$tmp/values" map "$batch/cut" '["$/1","$/2"]'
    projections "$tmp/values" "$batch/traces"
    rows "$batch/inventory" map "$batch/each" '["$k/{/0}","$r/{/0}/{/1}/0","$r/{/0}/{/1}/1",
        "$r/{/0}/{/1}/2","$r/{/0}/{/1}/3","$c/{@}/0","$t/{@}/0","$t/{@}/1"]' k "$batch/keys" \
        r "$batch/refs" c "$batch/cut" t "$batch/traces"
    write_gates
}

# write_gates requires the condition test around every call whose
# argument is a value that the condition leaves unwritten.
write_gates() {
    rows "$tmp/open" one '["$!each",["$!runs",["$!sort",["$!each",["$!where",
        ["$!each","$e",["$/0","$r/{/0}/{/1}/0","$t/{@}/0/0"]],"$/2"],["$/0","$/1"]]]],"$/0"]' \
        e "$batch/each" r "$batch/refs" t "$batch/traces"
    [ "$(proof_archive count "$tmp/open")" != 0 ] || return 0
    rows "$tmp/gates" map "$tmp/open" '["$/0","$p/{/0}/1/#calls/{/1}/0/0","$c/{/0}/2/{t/{/0}/3/{/1}}/0"]' \
        p "$batch/paths" c "$batch/flows" t "$batch/targets"
    holds 'ungated call' '["$!every","$g",["$!all",["$!equal","$/1/0","ConditionPassed()"],"$/1/2","$/2/2"]]' \
        g "$tmp/gates"
    rows "$tmp/request" map "$tmp/gates" '["$k/{/0}","$c/{/0}",[["$!first","$/2",2]]]' \
        k "$batch/keys" c "$batch/flows"
    conditions compiled "$tmp/request" "$tmp/gated"
    holds 'ungated call' '["$!every","$g",["$!equal","$",[["condition"]]]]' g "$tmp/gated"
}

# projected_edit SAIL C resolves the sample reduction again after a change.
projected_edit() {
    rm -rf "$work/edit"
    mkdir "$work/edit"
    cp "$1" "$work/edit/bodies"
    cp "$2" "$work/edit/codes"
    rows "$work/edit/fields" one '["$s/2"]' s "$audit/sample"
    lexical_contexts "$work/edit"
    rows "$work/edit/record" one '[["$!chain","$c/0",[[["$s/3","$s/4","$p/0/1/#calls/{s/5}/1",
        "$t/0/3/{s/5}",["$s/3","$s/4","ReduceOp","enum zReduceOp"]]]]]]' c "$work/edit/contexts" \
        s "$audit/sample" p "$work/edit/paths" t "$work/edit/targets"
    conditions writes "$work/edit/record" "$work/edit/reply" "$audit/tags"
}

write_controls() {
    : >"$tmp/rejected"
    rows "$tmp/chosen" one '["$!where","$r",["$!all",["$!equal","$/3","op"],["$!equal","$/0",
        "zdecode_fminnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp_maxnm_sisd"]]]' r "$audit/rows"
    rows "$tmp/last" one '["$!at","$c",["$!text","/",["$!minus","$c/#",1]]]' c "$tmp/chosen"
    rows "$audit/sample" one '["$b/{l/0}/2","$c/{l/0}",["$!pairs",["$!encode","$f/{l/0}/args"],
        "$f/{l/0}/slices"],"$l/3","$l/4","$l/1"]' l "$tmp/last" b "$arm/callers.json" \
        c "$audit/code" f "$arm/shapes.json"
    rows "$tmp/request" one '["$s/0","$s/1"]' s "$audit/sample"
    proof_call "$audit/edits" write_traces edits "$tmp/request"
    total=$(proof_archive count "$audit/edits")
    # The unchanged sample must pass the route that refuses the edits.
    rows "$tmp/edit.sail" one '["$s/0"]' s "$audit/sample"
    rows "$tmp/edit.c" one '["$s/1"]' s "$audit/sample"
    (projected_edit "$tmp/edit.sail" "$tmp/edit.c")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        for side in 0 1; do
            rows "$tmp/side.$side" one \
                "[\"\$!if\",[\"\$!equal\",\"\$e/$edit/1\",$side],\"\$e/$edit/2\",\"\$s/$side\"]" \
                e "$audit/edits" s "$audit/sample"
        done
        proof_archive array "$tmp/side.0" >"$tmp/edit.sail"
        proof_archive array "$tmp/side.1" >"$tmp/edit.c"
        reject "$(text "$audit/edits" "/$edit/0")" projected_edit "$tmp/edit.sail" "$tmp/edit.c"
        edit=$((edit + 1))
    done
    echo 'function HaveFP16Ext() = false' >"$tmp/impdefs"
    reject 'FP16 disabled' write_feature "$tmp/impdefs"
    echo '["0b00","0b01","0b11"]' >"$tmp/patterns"
    reject 'incomplete match' coverage "$tmp/patterns"
    rows "$tmp/unwritten" one '[[[[["num",0],["num",0]],[["num",0],["num",0]],[["num",0],["num",0]]],
        ["integer"]]]'
    reject uninitialized projections "$tmp/unwritten" "$tmp/projection"
    proof_archive strings "$tmp/rejected" >"$tmp/lines"
    rows "$1" one '["$!lines","$r/0"]' r "$tmp/lines"
    [ "$(proof_archive count "$1")" = 9 ] || proof_die 'missing guarded write controls'
}

writes_stage() {
    write_requests
    total=$(proof_archive count "$audit/keys")
    first=0
    while [ "$first" -lt "$total" ]; do
        part=$audit/part.$(printf '%06d' "$first")
        mkdir "$part"
        rows "$part/keys" slice "$audit/keys" "$first" 128
        rows "$part/samples" slice "$audit/samples" "$first" 128
        write_batch "$part"
        total=$(proof_archive count "$audit/keys")
        first=$((first + 128))
    done
    rows "$audit/inventory" gather "$audit"/part.*/inventory
    rows "$audit/prefixes" gather "$audit"/part.*/prefixes
    proof_call "$audit/found" write_traces inventory "$audit/inventory"
    for part in 0:bindings 1:locals 2:elided 3:traces 4:initial; do
        proof_json "$audit/found" "/${part%:*}" >"$audit/${part#*:}"
    done
    rows "$audit/positions" map "$audit/bindings" '["$/0","$/1","$/2"]'
    holds coverage '["$!equal",[2810,576],[["$!size",["$!runs",["$!sort","$p"]]],
        ["$!size",["$!runs",["$!sort",["$!each","$l",["$/0","$/1","$/2"]]]]]]]' p "$audit/positions" \
        l "$audit/locals"
    rows "$tmp/stale" one '["$!size",["$!where","$p",["$!more","$/4","$/3"]]]' p "$audit/prefixes"
    [ "$(cat "$tmp/stale")" = 68 ] || proof_die 'pre-write reads'
    write_runtime
    rows "$tmp/names" one '["$!sort","$i"]' i "$audit/initial"
    rows "$tmp/labels" map "$tmp/names" '["$","$"]'
    pieces "$tmp/bodies" "$tmp/labels"
    rows "$tmp/request" map "$tmp/names" '["$!with",
        ["$!join","z",["$!split","zz",["$!replace","$","zundefined_",""]]],
        ["$","$b/{^}",["$!encode","$e/{}/0"]]]' b "$tmp/bodies" e "$audit/enums"
    proof_call "$tmp/defaults" write_traces defaults "$tmp/request"
    write_controls "$tmp/controls"
    rows "$tmp/elisions" one '["$!runs",["$!sort","$e"]]' e "$audit/elided"
    rows "$audit/ordered" one '["$!sort","$l"]' l "$audit/locals"
    rows "$tmp/request" one '["$t","$e/*/0"]' t "$audit/traces" e "$tmp/elisions"
    proof_call "$tmp/expressions" write_traces writes "$tmp/request"
    proof_split "$tmp/expressions" "$tmp/keys" "$data/ExecutionWritesRows.lean"
    table prefixes "$audit/prefixes"
    table bindings "$audit/bindings"
    table positions "$audit/positions"
    table locals "$audit/ordered"
    table traces "$audit/traces"
    cp "$parent/operands/ExecutionOperands.lean" "$here/ExecutionWrites.lean" "$data/"
    rows "$tmp/summary" one '{"stale_controls":"$n","local_uses":["$!sum","$x/*/6/#"],
        "model":"$p/formals/model","dispatch":"$p/formals/dispatch","signatures":"$p/formals/report",
        "operands":"$p/operands/report","dimensions":"$p/dimensions/report",
        "runtime":"$p/operands/runtime","enum_defaults":"$d",
        "calls":["$!size",["$!set",["$!each","$q",["$!text","$/0"," ","$/1"]]]],
        "decoders":["$!size",["$!set","$q/*/0"]],"all_decoders":"$k/#","positions":"$q/#",
        "locals":"$l/#","programs":"$t/#","alternatives":["$!sum",["$!each","$b",["$!size",["$!at","$",
            ["$!text","/",["$!minus","$/#",1]]]]]],
        "kinds":["$!tally",["$!each","$b","$t/{/5}/1/0"]],"starts":["$!tally","$i/*/6/2/0"],
        "helpers":["$!tally",["$!flatten","$b/*/6"]],"controls":"$c",
        "with_replies":["$!size",["$!where",["$!each","$b",["$!at","$",["$!text","/",["$!minus","$/#",2]]]],
            ["$!more","$/#",0]]],
        "helper_values":["$!size",["$!where",["$!each","$b",["$!at","$",
            ["$!text","/",["$!minus","$/#",2]]]],["$!not",["$!every","$",["$!equal","$","ConditionPassed"]]]]],
        "elisions":"$e"}' n "$tmp/stale" x "$audit/prefixes" p "$stages" d "$tmp/defaults" \
        q "$audit/positions" k "$audit/keys" l "$audit/locals" t "$audit/traces" b "$audit/bindings" \
        i "$audit/inventory" c "$tmp/controls" e "$tmp/elisions"
    report pretty verified audited 1 <"$tmp/summary"
    echo "Verified 2,810 guarded arguments and 576 local dependencies. $(pin writes)"
}

# paired OUTPUT MODE SAIL C NAMES CNAMES compares the outcomes of two
# helper programs. The texts are objects and the names are arrays.
paired() {
    program "$tmp/pair.sail" "$3" "$5" sail
    program "$tmp/pair.c" "$4" "$6" c
    proof_archive array "$tmp/pair.sail" "$tmp/pair.c" >"$tmp/request"
    proof_call "$1" reply_tables "$2" "$tmp/request"
}

# refused PREFIX LABEL COMMAND... adds a refused change with the first
# part of its reason to $tmp/refused.
refused() {
    prefix=$1
    label=$2
    shift 2
    proof_attempt "$@"
    [ "$status" != 0 ] || proof_die "$prefix $label"
    printf '%s' "$label" >"$tmp/label"
    proof_archive strings "$tmp/label" "$tmp/refusal" >"$tmp/pair"
    rows "$tmp/line" lines "$tmp/pair" '"$"'
    { read -r one; read -r two; } <"$tmp/line"
    printf '%s[%s,%s]' "$comma" "$one" "$two" >>"$tmp/refused"
    comma=,
}
refusals_begin() { comma=; printf '[' >"$tmp/refused"; }
# refusals_end OUTPUT [whole] maps each label to its reason, by default up
# to the first colon.
refusals_end() {
    echo ']' >>"$tmp/refused"
    if [ "${2:-}" = whole ]; then rows "$tmp/reasons" map "$tmp/refused" '["$/0",["$!strip","$/1"]]'
    else
        rows "$tmp/reasons" map "$tmp/refused" \
            '["$/0",["$!at",["$!split",":",["$!strip","$/1"]],"/0"]]'
    fi
    rows "$1" one '["$!object","$r"]' r "$tmp/reasons"
}

# changed_program COMMAND SIDE KEY TEXT ARGUMENTS... runs a comparison with
# one changed helper. $1 names a function that takes both texts.
changed_pair() {
    compare=$1
    proof_archive object "$3" "$4" >"$tmp/change"
    cp "$sources/sail.json" "$tmp/changed.sail"
    cp "$sources/c.json" "$tmp/changed.c"
    if [ "$2" = 0 ]; then language=sail; else language=c; fi
    proof_archive overlay "$sources/$language.json" "$tmp/change" >"$tmp/changed.$language"
    "$compare" "$tmp/changed.reply" "$tmp/changed.sail" "$tmp/changed.c"
}

# changed_helpers COMMAND PREFIX RULES CHANGES tries every listed change.
changed_helpers() {
    total=$(proof_archive count "$3")
    [ "$(proof_archive count "$4")" = "$total" ] || proof_die 'missing helper change'
    rule=0
    while [ "$rule" -lt "$total" ]; do
        proof_json "$4" "/$rule" >"$tmp/rule.text"
        changed_label=$(text "$3" "/$rule/0")
        changed_side=$(proof_json "$3" "/$rule/1")
        changed_name=$(text "$3" "/$rule/2")
        refused "$2" "$changed_label" changed_pair "$1" "$changed_side" "$changed_name" "$tmp/rule.text"
        rule=$((rule + 1))
        total=$(proof_archive count "$3")
    done
}

immediates() { paired "$1" immediates "$2" "$3" "$sources/names.sail" "$sources/names.c"; }

# width_blocks fixed|scalable SAIL C compares how a decoder derives the
# element width. Both files hold an array with one string.
width_blocks() {
    rows "$tmp/request" one '["$s/0","$c/0"]' s "$2" c "$3"
    proof_call "$tmp/widths" reply_rows "helper-$1" "$tmp/request" "$here/reply_rows/width_blocks.json"
    text "$tmp/widths" /0 >"$tmp/expected"
    text "$tmp/widths" /1 >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
}

# helper_inputs selects the arguments that call an immediate or shift
# helper and reads both texts of their decoders.
helped=$work/helped
helper_inputs() {
    mkdir "$helped"
    open_positions "$tmp/open"
    rows "$helped/rows" one '["$!each",["$!where","$o",["$!equal","$/8","helpers"]],["$!first","$",8]]' \
        o "$tmp/open"
    rows "$helped/keys" one '["$!set","$r/*/0"]' r "$helped/rows"
    holds 'wrong helper set' '["$!equal",["$r/#","$k/#"],[372,236]]' r "$helped/rows" k "$helped/keys"
    dispatch_parent
    arm_shapes
    arm_model
    proof_archive strings "$arm/text" >"$tmp/whole"
    holds 'unexpected FP16 helper' '["$!equal",["$!count","$w/0","function HaveFP16Ext() = true\n"],1]' \
        w "$tmp/whole"
    features=$(option root)/feature-bank
    proof_archive read "$features/report.json" 1048576 "$(proof_value "$boot" /features)" \
        >"$tmp/features" || exit 1
    holds 'A64 feature order' '["$!all",["$!equal",["$!count","$w/0","function HaveAArch32() = true\n"],1],
        ["$!equal","$f/model","$p/formals/model"],["$!equal",["$!first",["$!rest","$f/features",4],4],
            ["FEAT_AA64EL0","FEAT_AA64EL1","FEAT_AA64EL2","FEAT_AA64EL3"]]]' w "$tmp/whole" \
        f "$tmp/features" p "$stages"
    echo '[["zIsFeatureImplemented","zIsFeatureImplemented"],["znum_of_Feature","znum_of_Feature"]]' \
        >"$tmp/labels"
    pieces "$tmp/fragments" "$tmp/labels"
    for name in zIsFeatureImplemented znum_of_Feature; do
        holds "feature helper $name" "[\"\$!equal\",[\"\$!digest\",\"\$c/$name\"],\"\$f/fragments/$name\"]" \
            c "$tmp/fragments" f "$tmp/features"
    done
    rows "$tmp/modules" one '["$!each",["$!entries","$f/modules"],["$!join"," ","$"]]' f "$tmp/features"
    : >"$tmp/names"
    [ "$(proof_archive count "$tmp/modules")" = 0 ] || proof_archive lines "$tmp/modules" >"$tmp/names"
    while read -r name digest; do
        [ -n "$name" ] || continue
        proof_archive read "$features/$name.lean" 2097152 "$digest" >/dev/null || exit 1
    done <"$tmp/names"
    immediate_sources
    rows "$tmp/labels" map "$helped/keys" '["$","$"]'
    pieces "$helped/code" "$tmp/labels"
    holds 'unbound site' '["$!every","$k",["$!all",["$!equal","$b/{}/0","$s/{}/target"],
        ["$!equal","$b/{}/1",["$!chain","$s/{}/calls/*/0","$s/{}/pruned"]]]]' k "$helped/keys" \
        b "$arm/callers.json" s "$parent/formals/sites.json"
    holds 'dispatch input' '["$!every","$k",["$!all",["$!equal",["$!shape","$f/{}/args"],"$f/{}/pattern"],
        ["$!equal","$d/{}/slices","$f/{}/slices"]]]' k "$helped/keys" f "$arm/shapes.json" \
        d "$parent/dispatch/bindings.json"
    holds 'wrong decoder entry' '["$!every","$k",["$!equal",["$!parameters","$","$c/{}"],
        ["$!join",", ",["$!each",["$!encode","$f/{}/args"],["$!text","uint64_t ","$"]]]]]' \
        k "$helped/keys" c "$helped/code" f "$arm/shapes.json"
}

# helper_records observes the writers of each selected argument.
helper_records() {
    rows "$helped/bodies" map "$helped/keys" '"$b/{}/2"' b "$arm/callers.json"
    operand_rows sail "$helped/bodies" "$helped/sails"
    rows "$helped/widths" map "$helped/keys" '["$!object",["$!each",
        ["$!entries",["$!pairs",["$!encode","$f/{}/args"],"$f/{}/slices"]],["$/0","$/1/1"]]]' \
        f "$arm/shapes.json"
    rows "$tmp/request" map "$helped/keys" '["$c/{}",["$!merge","$w/{@}","$s/{@}/0"]]' \
        c "$helped/code" w "$helped/widths" s "$helped/sails"
    operand_rows target "$tmp/request" "$helped/targets"
    rows "$tmp/at" one '["$!object",["$!each","$k",["$","$@"]]]' k "$helped/keys"
    rows "$helped/places" map "$helped/rows" '["$a/{/0}","$/1","$/3","$/4","$/5"]' a "$tmp/at"
    # An anonymous argument has a trace. A named one has a binding and a tree.
    rows "$tmp/request" map "$helped/places" '["$s/{/0}","$t/{/0}",["$!if",["$!equal","$/4","anonymous"],
        {},"$w/{/0}"],[[["$!if",["$!equal","$/4","anonymous"],"trace","binding"],"$/2","$/3","$/1"]]]' \
        s "$helped/sails" t "$helped/targets" w "$helped/widths"
    operand_rows query "$tmp/request" "$helped/first"
    rows "$tmp/request" map "$helped/places" '["$s/{/0}","$t/{/0}",{},
        [[["$!if",["$!equal","$/4","anonymous"],"trace","named"],"$/2","$/3","$/1"]]]' \
        s "$helped/sails" t "$helped/targets"
    operand_rows query "$tmp/request" "$helped/second"
    # A C tree may only use writes before the call. The first bad row gives
    # the reason.
    rows "$tmp/late" one '["$!where",["$!each",["$!each","$r",["$a/{@}/0","$a/{@}/1","$/6/0",
            ["$!equal",["$!default","$/6/2",null],["id","datasize"]]]],
        ["$!with",["$!if",["$!equal","$/2","asl"],"zis_unsigned",
            ["$!if",["$!all",["$!equal","$/2","vfp_imm"],["$!not","$/3"]],"zesizze",null]],
            ["$!if",["$!equal","$",null],null,
            ["$!if",["$!all",["$!equal","$","zesizze"],
                ["$!equal",["$!default","$s/{^/0}/6/esize",null],null]],"unresolved source operand esize",
            ["$!with",[["$!default","$t/{^/0}/0/{}",[]],"$t/{^/0}/3/{^/1}",
                    ["$!default","$t/{^/0}/4/{}",null],
                    ["$!default","$t/{^/0}/6/{}",["$!text","unresolved operand ","$"]],
                    ["$!text","unordered or missing writes ","$"]],
                ["$!if",["$!not",["$!all",["$!more","$/0/#",0],["$!more","$/1",["$!at","$/0",
                    ["$!text","/",["$!minus","$/0/#",1],"/0"]]]]],"$/4",
                    ["$!if",["$!equal","$/2",null],"$/3",null]]]]]]],["$!not",["$!equal","$",null]]]' \
        r "$helped/rows" a "$helped/places" t "$helped/targets" s "$helped/sails"
    [ "$(proof_archive count "$tmp/late")" = 0 ] || proof_die "$(text "$tmp/late" /0)"
    rows "$tmp/widths.used" one '["$!each",["$!runs",["$!sort",["$!each",
        ["$!where","$r",["$!equal","$/6/0","vfp_imm"]],["$/0",["$!if",["$!equal","$/6/2",["id","datasize"]],
            "fixed","scalable"]]]]],"$/0"]' r "$helped/rows"
    total=$(proof_archive count "$tmp/widths.used")
    width=0
    while [ "$width" -lt "$total" ]; do
        rows "$tmp/width.sail" one "[\"\$b/{w/$width/0}/2\"]" b "$arm/callers.json" w "$tmp/widths.used"
        rows "$tmp/width.c" one "[\"\$c/{w/$width/0}\"]" c "$helped/code" w "$tmp/widths.used"
        width_blocks "$(text "$tmp/widths.used" "/$width/1")" "$tmp/width.sail" "$tmp/width.c"
        width=$((width + 1))
    done
    rows "$helped/records" map "$helped/rows" '["$!with",["$","$a/{@}/0","$a/{@}/1"],["$/0",
        ["$!if",["$!equal","$/0/5","anonymous"],"anonymous","$x/{@}/0"],"$y/{@}/0/0","$y/{@}/0/1",
        "$g/{b/{/0/0}/0}/parameters/{/0/2}/3",["$!pairs","$f/{/0/0}/args","$f/{/0/0}/slices"],
        ["$!if",["$!equal","$/0/6/0","undefined"],"$s/{/1}/2/{/0/3}",
        ["$!if",["$!equal","$/0/6/0","undefined_enum"],"$s/{/1}/1/{/0/3}",
        ["$!if",["$!equal","$/0/6/0","simd_imm"],"$c/{/0/0}",
        ["$!if",["$!equal","$/0/6/0","asl"],["$s/{/1}/2/is_unsigned","$t/{/1}/4/zis_unsigned","$c/{/0/0}"],
        ["$!if",["$!all",["$!equal","$/0/6/0","vfp_imm"],["$!not",["$!equal","$/0/6/2",["id","datasize"]]]],
            ["$s/{/1}/6/esize","$t/{/1}/4/zesizze"],null]]]]]]]' a "$helped/places" x "$helped/first" \
        y "$helped/second" g "$parent/formals/signatures.json" b "$arm/callers.json" \
        f "$arm/shapes.json" s "$helped/sails" t "$helped/targets" c "$helped/code"
}

# helper_controls OUTPUT changes a helper or a width at a time.
helper_controls() {
    edits=$here/reply_tables/immediate_edits.json
    proof_archive array "$sources/sail.json" "$sources/c.json" "$edits" >"$tmp/request"
    proof_call "$tmp/changes" reply_tables immediate-edits "$tmp/request"
    refusals_begin
    changed_helpers immediates 'accepted mutation' "$edits" "$tmp/changes"
    rows "$tmp/fixed" one '["$!where","$k",["$!starts","$","zdecode_fmov_float_imm"]]' k "$helped/keys"
    for case in fixed:0b10 scalable:0b00; do
        kind=${case%:*}
        if [ "$kind" = fixed ]; then decoder=$(text "$tmp/fixed" /0); else decoder=zdecode_FDUP_Z_I__; fi
        rows "$tmp/width.sail" one "[\"\$b/$decoder/2\"]" b "$arm/callers.json"
        rows "$tmp/width.c" one "[\"\$c/$decoder\"]" c "$helped/code"
        holds 'inactive width mutation' "[\"\$!all\",[\"\$!has\",\"\$s/0\",\"${case#*:}\"],
            [\"\$!has\",\"\$c/0\",\"${case#*:}\"]]" s "$tmp/width.sail" c "$tmp/width.c"
        for language in sail c; do
            rows "$tmp/width.changed" one "[[\"\$!replace\",\"\$x/0\",\"${case#*:}\",\"0b01\"]]" \
                x "$tmp/width.$language"
            if [ $language = sail ]; then
                refused 'accepted mutation' "Sail ${kind}_width" width_blocks $kind "$tmp/width.changed" "$tmp/width.c"
            else refused 'accepted mutation' "C ${kind}_width" width_blocks $kind "$tmp/width.sail" "$tmp/width.changed"
            fi
        done
    done
    refusals_end "$1"
    holds 'missing helper controls' '["$!equal",["$!size",["$!keys","$e"]],30]' e "$1"
}

sources=$work/immediate
immediate_names() {
    rows "$sources/names.sail" map "$sources/sail.json" '"$/0"'
    rows "$sources/names.c" one '["$!chain","$p/immediate","$p/immediate_extra"]' p "$programs"
}

# runtime_digest OUTPUT is the digest of the runtime profile.
runtime_digest() {
    runtime "$tmp/functions"
    proof_archive compact "$tmp/functions" >"$tmp/profile"
    printf '"%s"' "$(proof_archive digest "$tmp/profile")" >"$1"
}

# trial_harness KIND OUTPUT fills the C template of one native trial.
trial_harness() {
    model_interface "$tmp/layout"
    trials=$here/operand_trials
    proof_call "$2" operand_trials "$1-c" "$trials/expected.json" "$arm/model.c" "$tmp/layout" \
        "$trials/$1.c.in"
}

helpers_stage() {
    runtime_digest "$work/runtime"
    helper_inputs
    immediate_names
    helper_records
    immediates "$tmp/immediates" "$sources/sail.json" "$sources/c.json"
    proof_archive array "$helped/records" "$sources/orders.json" "$tmp/immediates" >"$tmp/parts"
    rows "$tmp/request" one '["$p/0","$p/1","$p/2/0","$p/2/1"]' p "$tmp/parts"
    proof_call "$tmp/rendered" reply_rows helper-render "$tmp/request" "$here/reply_rows/HelperRows.lean.in"
    helper_controls "$work/controls"
    cp "$here/ExecutionOperands.lean" "$here/ExecutionHelpers.lean" "$data/"
    cmp -s "$data/ExecutionOperands.lean" "$parent/operands/ExecutionOperands.lean" ||
        proof_die 'changed base proof'
    text "$tmp/rendered" /3 >"$data/HelperRows.lean"
    trial_harness helpers "$data/helpers.c"
    rows "$data/projection.json" one '["$o","$i/0","$i/1"]' o "$sources/orders.json" i "$tmp/immediates"
    proof_call "$tmp/wires" operand_trials wires "$data/projection.json"
    native_trial "$data/helpers.c" "$data/observed.bin"
    for part in 0:rules 1:deterministic 2:choices; do
        proof_json "$tmp/rendered" "/${part%:*}" >"$tmp/${part#*:}"
        table "${part#*:}" "$tmp/${part#*:}"
    done
    rows "$tmp/positions" map "$helped/rows" '["$!first","$",3]'
    table positions "$tmp/positions"
    rows "$tmp/bodies" one '["$s","$c"]' s "$sources/sail.json" c "$sources/c.json"
    rows "$tmp/summary" one '{"model":"$p/formals/model","operands":"$p/operands/report",
        "signatures":"$p/formals/report","dimensions":"$p/dimensions/report",
        "bindings":"$p/formals/dispatch","features":"$b/features","object":"$b/object",
        "executable":"$x","runtime":"$t","bodies":"$d","counts":["$!tally","$r/*/6/0"],
        "decoders":"$k/#","calls":["$!size",["$!set",["$!each","$r",["$!text","$/0"," ","$/1"]]]],
        "deterministic":"$f/#","choices":"$c/#","positions":"$r/#",
        "rules":["$!size",["$!runs",["$!sort","$u"]]],"controls":"$e","changed_trees":"$r/#",
        "statements":{"sail":"$i/2/0","c":"$i/2/1"},"observations":"$n"}' p "$stages" b "$boot" \
        x "$work/executable" t "$work/runtime" d "$(quoted_digest "$tmp/bodies")" r "$helped/rows" \
        k "$helped/keys" f "$tmp/deterministic" c "$tmp/choices" u "$tmp/rules" e "$work/controls" \
        i "$tmp/immediates" n "$(observations 8)"
    # The proof replay comes before the comparison of the native output.
    expected=$tmp/wires
    mismatch='wrong native helper observation'
    report pretty verified proof_checks 1 41 'incomplete proofs' <"$tmp/summary"
    echo 'Checked 372 helper positions (270 deterministic, 102 choice),' \
        "34353 observations, 402 mutations and 41 proof dependencies. $(pin helpers)"
}
quoted_digest() {
    printf '"%s"' "$(proof_archive digest "$1")" >"$work/digest"
    echo "$work/digest"
}
# observations WIDTH counts the words in the native output.
observations() {
    echo $(($(wc -c <"$data/observed.bin") / $1)) >"$work/observations"
    echo "$work/observations"
}

carries() { paired "$1" carry "$2" "$3" "$sources/names.sail" "$sources/names.c"; }

# carry_transfer A32|T32 SAIL C compares how a decoder reads the carry
# flag and both results of the expansion. It leaves the C text in
# $tmp/actual.
carry_transfer() {
    rows "$tmp/request" one "[\"\$s/0\",\"\$c/0\",$1]" s "$2" c "$3"
    proof_call "$tmp/transfer" reply_rows carry-transfer "$tmp/request" "$here/reply_rows/carry_blocks.json"
    text "$tmp/transfer" /0 >"$tmp/expected"
    text "$tmp/transfer" /1 >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
}

carry_controls() {
    edits=$here/reply_rows/carry_edits.json
    proof_archive array "$sources/sail.json" "$sources/c.json" "$edits" >"$tmp/request"
    proof_call "$tmp/changes" reply_tables mutations "$tmp/request"
    refusals_begin
    changed_helpers carries accepted "$edits" "$tmp/changes"
    for thumb in false true; do
        [ -e "$work/example.$thumb.sail" ] || continue
        if [ $thumb = true ]; then name=T32ExpandImm_C; else name=A32ExpandImm_C; fi
        rows "$tmp/order" one '[["$!replace","$s/0","(imm32, carry)","(carry, imm32)"]]' \
            s "$work/example.$thumb.sail"
        rows "$tmp/carry" one '[["$!replace","$c/0","zPSTATE.zC","zPSTATE.zN"]]' c "$work/example.$thumb.c"
        rows "$tmp/second" one '[["$!replace","$c/0","zcarry = ztup__1","zcarry = ztup__0"]]' \
            c "$work/example.$thumb.c"
        refused accepted "$name order" carry_transfer $thumb "$tmp/order" "$work/example.$thumb.c"
        refused accepted "$name carry" carry_transfer $thumb "$work/example.$thumb.sail" "$tmp/carry"
        refused accepted "$name second" carry_transfer $thumb "$work/example.$thumb.sail" "$tmp/second"
    done
    refusals_end "$1"
    holds 'missing carry controls' '["$!equal",["$!size",["$!keys","$e"]],14]' e "$1"
}

carry_stage() {
    proof_pinned writes "$(option writes)" "$(pin writes)"
    holds 'different carry parent' '["$!all",["$!equal","$w/model","$p/formals/model"],
        ["$!equal","$w/operands","$p/operands/report"]]' w "$parent/writes/report.json" p "$stages"
    rows "$work/carried" select "$parent/writes/bindings.json" '["$!not",["$!every","$/6",
        ["$!not",["$!any",["$!ends","$","a32_carry"],["$!ends","$","t32_carry"]]]]]'
    open_positions "$tmp/open"
    rows "$tmp/history" select "$tmp/open" '["$!all",["$!equal","$/6/0","writes"],
        ["$!has",["$!json","$/6"],"32_carry"]]'
    proof_archive array "$work/carried" "$tmp/history" "$parent/writes/traces.json" >"$tmp/request"
    proof_call "$work/sites" reply_rows carry-sites "$tmp/request"
    arm_bodies
    immediate_sources
    proof_json "$work/plan.json" /helpers >"$sources/names.sail"
    cp "$sources/names.sail" "$sources/names.c"
    for language in sail c; do
        rows "$tmp/kept" one '["$!object",["$!each","$n",["$","$s/{}"]]]' n "$sources/names.sail" \
            s "$sources/$language.json"
        cp "$tmp/kept" "$sources/$language.json"
    done
    carries "$work/carry" "$sources/sail.json" "$sources/c.json"
    rows "$tmp/labels" one '["$!each",["$!set","$s/*/0"],["$","$"]]' s "$work/sites"
    pieces "$tmp/code" "$tmp/labels"
    total=$(proof_archive count "$work/sites")
    site=0
    printf '[' >"$tmp/transfers"
    while [ "$site" -lt "$total" ]; do
        thumb=$(proof_json "$work/sites" "/$site/4")
        rows "$work/example.$thumb.sail" one "[\"\$b/{s/$site/0}/2\"]" b "$arm/callers.json" s "$work/sites"
        rows "$work/example.$thumb.c" one "[\"\$c/{s/$site/0}\"]" c "$tmp/code" s "$work/sites"
        carry_transfer "$thumb" "$work/example.$thumb.sail" "$work/example.$thumb.c"
        [ "$site" = 0 ] || printf ',' >>"$tmp/transfers"
        printf '["%s","%s"]' "$(text "$work/sites" "/$site/0")" "$(proof_archive digest "$tmp/actual")" \
            >>"$tmp/transfers"
        site=$((site + 1))
        total=$(proof_archive count "$work/sites")
    done
    echo ']' >>"$tmp/transfers"
    rows "$work/transfers" one '["$!object",["$!each",["$!entries",["$!group","$t"]],["$/0","$/1/0"]]]' t "$tmp/transfers"
    carry_controls "$work/controls"
    proof_json "$work/carry" /1 >"$tmp/banks"
    table patterns "$tmp/banks"
    proof_call "$tmp/wires" operand_trials carry "$data/patterns.json"
    [ "$(wc -c <"$tmp/wires")" -eq 262144 ] || proof_die 'different native expansion'
    model_interface "$tmp/layout"
    proof_call "$data/carry.c" reply_rows carry-c "$arm/model.c" "$tmp/layout" "$here/reply_rows/carry.c.in"
    from=writes
    modules_of ExecutionOperands ExecutionWrites ExecutionWritesRows
    cp "$here/ExecutionHelpers.lean" "$here/ExecutionCarry.lean" "$data/"
    proof_archive array "$work/sites" "$tmp/banks" >"$tmp/request"
    proof_call "$data/CarryRows.lean" reply_rows carry-render "$tmp/request" "$here/reply_rows/CarryRows.lean.in"
    runtime_digest "$work/runtime"
    native_trial "$data/carry.c" "$data/observed.bin"
    rows "$tmp/positions" map "$work/carried" '["$!first","$",3]'
    table positions "$tmp/positions"
    table sites "$work/sites"
    rows "$tmp/summary" one '{"positions":"$r/#","calls":"$s/#","writes":"$p/writes/report",
        "traces":["$!tally",["$!each","$r",["$!text","$/5"]]],"transfers":"$t","model":"$p/formals/model",
        "object":"$b/object","runtime":"$u","executable":"$x","pairs":"$n","controls":"$e","swapped":"$r/#",
        "statements":{"sail":"$c/0/0","c":"$c/0/1"},"bodies":[
            ["$!object",["$!each",["$!entries","$y"],["$/0",["$!digest","$/1"]]]],
            ["$!object",["$!each",["$!entries","$z"],["$/0",["$!digest","$/1"]]]]]}' \
        r "$work/carried" s "$work/sites" p "$stages" t "$work/transfers" b "$boot" u "$work/runtime" \
        x "$work/executable" n "$(observations 16)" e "$work/controls" c "$work/carry" \
        y "$sources/sail.json" z "$sources/c.json"
    expected=$tmp/wires
    mismatch='different native expansion'
    report pretty validated audited 1 70 'unexpected proof dependency count' <"$tmp/summary"
    echo 'Checked 34 tuple components, 16384 native pairs, 48 controls and' \
        "70 proof dependencies. $(pin carry)"
}
