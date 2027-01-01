# The SME dimensions that the operand archive leaves open.
# operand_proofs.sh sources this file.
sme=$arm/src/instrs64_sme.sail

# dimension_cases OUTPUT collects the decoders that pass a dimension.
dimension_cases() {
    arm_bodies
    arm_shapes
    arm_model
    rows "$tmp/labels" one '["$!each",["$!where",["$!entries","$s"],["$!not",["$!every","$/1/calls",
        ["$!every","$/2",["$!not",["$!starts","$","dimension_"]]]]]],["$/0","$/0"]]' s "$parent/formals/sites.json"
    pieces "$tmp/code" "$tmp/labels"
    rows "$tmp/declared" map "$tmp/labels" '["$/0","$/1","unit"]'
    pieces "$tmp/scratch" "$tmp/declared"
    holds 'different Sail calls' '["$!every","$l",["$!with",["$b/{/0}","$s/{/0}"],["$!all",
        ["$!equal","$/0/0","$/1/target"],["$!equal","$d/{/0/0}/0","src/instrs64_sme.sail"],
        ["$!equal","$/0/1","$/1/calls/*/0"],["$!equal","$/1/pruned",[]]]]]' l "$tmp/labels" \
        b "$arm/callers.json" s "$parent/formals/sites.json" d "$arm/declarations.json"
    holds 'Sail entry' '["$!every","$l",["$!equal","$f/{/0}/pattern",["$!shape","$f/{/0}/args"]]]' \
        l "$tmp/labels" f "$arm/shapes.json"
    rows "$tmp/request" map "$tmp/labels" '["$!rest","$d/{b/{/0}/0}",2]' b "$arm/callers.json" \
        d "$arm/declarations.json"
    proof_call "$tmp/profiles" execution_abi signature "$tmp/request"
    proof_archive strings "$sme" >"$tmp/file"
    rows "$1" map "$tmp/labels" '{"key":"$/0","target":"$d/{b/{/0}/0}/1",
        "fields":["$!entries",["$!pairs","$f/{/0}/args","$f/{/0}/slices"]],
        "parameters":["$!each","$p/{@}/0",["$/0","$/3"]],"domains":"$p/{@}/1",
        "dims":"$p/{@}/2","site":"$s/{/0}","line":["$!add",["$!count",["$!at",["$!split",
        ["$!text",["$!replace","$/0","zdecode_","function decode_"]," "],"$t/0"],"/0"],"\n"],4],
        "scratch":["$!object",["$!each",["$!where",["$!lines","$x/{/0}"],["$!any",
        ["$!starts","$","sail_int zghz3"],["$!starts","$","lbits zghz3"]]],["$!with",
        ["$!split"," ",["$!replace","$",";",""]],["$/1","$/0"]]]],
        "shapes":["$!each","$r/calls/{/0}","$r/rows/{}"],"indices":"$r/calls/{/0}",
        "body":"$b/{/0}/2","code":"$c/{/0}"}' d "$arm/declarations.json" b "$arm/callers.json" \
        f "$arm/shapes.json" p "$tmp/profiles" s "$parent/formals/sites.json" t "$tmp/file" \
        x "$tmp/scratch" r "$parent/operands/positions.json" c "$tmp/code"
}

# dimension_row CASE OUTPUT checks one decoder. A computed size also needs
# the original C statements, including the names of their scratch state.
dimension_row() {
    text "$1" /code >"$tmp/dimension.c"
    proof_call "$tmp/parsed" body_syntax function c "$tmp/dimension.c"
    rows "$tmp/head" one '["$!with",["$!split","(",["$!at",["$!lines","$c/code"],"/0"]],
        ["$!chain",["$!split"," ","$/0"],[["$!each",["$!split",", ",["$!replace","$/1",")",""]],
        ["$!split"," ","$"]]]]]' c "$1"
    holds 'wrong definition' '["$!equal",["$h/1","$h/2/*/1"],["$p/0","$p/1"]]' h "$tmp/head" p "$tmp/parsed"
    rows "$tmp/calls" one '["$!calls","$c/code"]' c "$1"
    rows "$tmp/request" one '["$c/body","$c/target","$c/fields","$c/parameters","$c/domains","$c/dims",
        "$c/site/calls","$c/key","$c/site/target","$h",true,
        ["$!each","$n",["$/0","$/1",["$!split",", ","$/2"]]],"$c/scratch","$c/line","$c/shapes",
        "$c/indices","$p/2"]' c "$1" h "$tmp/head" n "$tmp/calls" p "$tmp/parsed"
    proof_call "$2" operand_inventory :dimension "$tmp/request"
    slot=$(proof_json "$2" /size_slot)
    [ "$slot" != null ] || return 0
    holds 'missing C call' '["$!equal","$n/#","$c/site/calls/#"]' n "$tmp/calls" c "$1"
    rows "$tmp/before" one '["$!each","$c/site/calls",[["$!text","int64_t ","$/1/1",";"],
        ["$!at",["$!split",["$!text","$n/{@}/0"," = ","$n/{@}/1","(","$n/{@}/2",");"],"$c/code"],"/0"],
        "$/1/0","$/1/1"]]' c "$1" n "$tmp/calls"
    holds 'substring not found' '["$!every","$b",["$!has","$/1","$/0"]]' b "$tmp/before"
    rows "$tmp/blocks" map "$tmp/before" '["$!with",["$!split","$/0","$/1"],
        [["$!text","$^/0",["$!at","$",["$!text","/",["$!minus","$/#",1]]]],"$^/2","$^/3"]]'
    parts=$(proof_archive count "$tmp/blocks")
    part=0
    while [ "$part" -lt "$parts" ]; do
        rows "$tmp/request" one "[\"\$b/$part/1\",\"zesizze\"]" b "$tmp/blocks"
        proof_call "$tmp/expected" execution_abi fragment "$tmp/request" "$here/execution_abi/Dimension.c.in"
        text "$tmp/blocks" "/$part/0" >"$tmp/actual"
        same_text "$tmp/expected" "$tmp/actual"
        rows "$tmp/request" one "[[\"\$b/$part/0\",\"\$b/$part/2\",\"\$c/scratch\",
            [\"\$!default\",\"\$m/zgaz34\",\"zgaz34\"]]]" b "$tmp/blocks" c "$1" m "$tmp/mapping"
        proof_call "$tmp/block" execution_abi dimension "$tmp/request"
        part=$((part + 1))
    done
}

# dimension_controls OUTPUT changes the sources of one decoder with a
# computed size and one with a folded size.
dimension_controls() {
    plan=$here/operand_inventory/dimension-edits.json
    rows "$tmp/originals" one '{"Sail":"$c/body","computed":"$c/code","folded":"$f/code"}' \
        c "$work/computed" f "$work/folded"
    proof_call "$tmp/changes" operand_inventory :dimension-edits "$tmp/originals" "$plan"
    refusals_begin
    total=$(proof_archive count "$tmp/changes")
    change=0
    while [ "$change" -lt "$total" ]; do
        case $(text "$tmp/changes" "/$change/1") in
            Sail) sample=computed field=body ;;
            *) sample=$(text "$tmp/changes" "/$change/1") field=code ;;
        esac
        rows "$tmp/case" one "[\"\$!merge\",\"\$s\",{\"$field\":\"\$e/$change/2\"}]" s "$work/$sample" \
            e "$tmp/changes"
        refused 'accepted mutation' "$(text "$tmp/changes" "/$change/0")" dimension_row "$tmp/case" "$tmp/changed"
        change=$((change + 1))
    done
    rows "$tmp/case" one '["$!merge","$s",{"shapes":["$!chain",
        [["$!chain",["$!first","$s/shapes/0",1],[["integer_literal",512]],["$!rest","$s/shapes/0",2]]],
        ["$!rest","$s/shapes",1]]}]' s "$work/computed"
    refused 'accepted mutation' 'reused slot' dimension_row "$tmp/case" "$tmp/changed"
    refusals_end "$1" whole
    holds 'incomplete dimension controls' '["$!equal",["$!size",["$!keys","$e"]],21]' e "$1"
}

dimensions_stage() {
    formals_parent
    proof_pinned operands "$(option operands)" "$operands"
    holds 'changed operand input' '["$!equal",["$o/signatures","$o/model"],["$p/formals/report",
        "$p/formals/model"]]' o "$parent/operands/report.json" p "$stages"
    cmp -s "$parent/operands/ExecutionOperands.lean" "$here/ExecutionOperands.lean" ||
        proof_die 'changed operand input'
    checked_runtime
    cp "$tmp/sail.c" "$work/sail.c"
    dimension_cases "$work/cases"
    mkdir "$work/dimension.rows"
    count=$(proof_archive count "$work/cases")
    row=0
    while [ "$row" -lt "$count" ]; do
        proof_json "$work/cases" "/$row" >"$work/case"
        dimension_row "$work/case" "$work/dimension.rows/$(printf '%04d' "$row")"
        if [ "$(proof_json "$work/dimension.rows/$(printf '%04d' "$row")" /size_slot)" = null ]; then
            sample=folded
        else sample=computed
        fi
        [ -e "$work/$sample" ] || cp "$work/case" "$work/$sample"
        row=$((row + 1))
    done
    proof_archive array "$work/dimension.rows"/* >"$tmp/checked"
    rows "$work/dimensions" table "$work/cases" '["$/key","$r/{@}"]' r "$tmp/checked"
    dimension_controls "$work/controls"
    proof_call "$tmp/output" operand_inventory :dimension-rows "$work/dimensions" \
        "$here/operand_inventory/DimensionRows.lean.in" "$arm/src/prelude.sail" "$work/sail.c"
    proof_split "$tmp/output" "$tmp/totals" "$data/DimensionRows.lean"
    cp "$here/ExecutionOperands.lean" "$here/ExecutionDimensions.lean" "$data/"
    proof_archive pretty "$work/dimensions" >"$data/dimensions.json"
    rows "$tmp/summary" one '["$!merge","$t",{"model":"$p/formals/model","operands":"$p/operands/report",
        "signatures":"$p/formals/report","runtime":"$p/operands/runtime","controls":"$c"}]' \
        t "$tmp/totals" p "$stages" c "$work/controls"
    replay='fresh replay'
    report pretty verified proof_checks 1 31 'incomplete supplement' <"$tmp/summary"
    echo "Checked 195 guarded SME calls, 21 edits and 31 proof dependencies. $(pin dimensions)"
}
