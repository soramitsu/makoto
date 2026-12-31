# Stages that read the generated decoders. operand_proofs.sh sources this
# file after operand_tables.sh.

# decoder_corpus reads both texts of every decoder with a direct call. The
# arrays below $corpus follow the order of keys.json. `source` and `target`
# keep the original texts for the exit and location checks. The adapted
# texts serve only for the reconstruction of lexical paths.
corpus=$work/corpus
decoder_corpus() {
    arm_shapes
    formals_parent
    dispatch_parent
    proof_pinned sites "$(option operands)/sites" "$(pin sites)"
    mkdir "$corpus"
    rows "$corpus/keys.json" one '["$!keys","$s"]' s "$parent/formals/sites.json"
    rows "$tmp/labels" map "$corpus/keys.json" '["$","$"]'
    pieces "$corpus/code.json" "$tmp/labels"
    rows "$tmp/rows" map "$corpus/keys.json" '["$","$s/{}/target","$s/{}/calls","$s/{}/pruned",
        "$b/{}/0","$b/{}/1",["$!shape","$f/{}/args"],"$f/{}/pattern",["$!encode","$f/{}/args"],
        "$f/{}/slices","$d/{}/slices",["$!parameters","$","$c/{}"],["$!calls","$c/{}"],"$b/{}/2","$c/{}"]' \
        s "$parent/formals/sites.json" b "$arm/callers.json" f "$arm/shapes.json" \
        d "$parent/dispatch/bindings.json" c "$corpus/code.json"
    proof_archive array "$tmp/rows" "$parent/sites/labels.json" >"$tmp/request"
    proof_call "$corpus/adapted" inner_events corpus "$tmp/request" "$here/inner_events/events.json"
    same_count "$corpus/adapted" "$corpus/keys.json" 'missing adapted decoder'
    rows "$corpus/source.json" one '"$a/*/0"' a "$corpus/adapted"
    rows "$corpus/target.json" map "$corpus/adapted" \
        '["$!if",["$!equal","$/2",null],"$c/{k/{@}}","$/2"]' c "$corpus/code.json" k "$corpus/keys.json"
    rows "$corpus/fields.json" map "$corpus/keys.json" \
        '["$!pairs",["$!encode","$f/{}/args"],"$f/{}/slices"]' f "$arm/shapes.json"
}

# observed_sail writes $corpus/observed.json, the events of each source.
observed_sail() {
    rows "$tmp/adapted" one '"$a/*/1"' a "$corpus/adapted"
    syntax normal "$tmp/adapted" "$tmp/normal"
    lines_of "$tmp/normal" "$tmp/statements"
    events mark "$tmp/statements" "$tmp/marked"
    syntax sail "$tmp/marked" "$tmp/scans"
    rows "$tmp/calls" map "$tmp/scans" '["$!default","$/1/#calls",[]]'
    rows "$tmp/names" map "$tmp/calls" '"$/*/2"'
    events source "$tmp/names" "$tmp/tagged"
    same_count "$tmp/tagged" "$tmp/calls" 'missing source events'
    rows "$corpus/observed.json" map "$tmp/tagged" \
        '["$!each","$",[["$/1","$/2"],"$c/{^@}/{/0}/0","$c/{^@}/{/0}/1"]]' c "$tmp/calls"
}

# observed_c writes $corpus/generated.json, the events of each C body.
observed_c() {
    syntax prepare "$corpus/target.json" "$tmp/prepared"
    lines_of "$tmp/prepared" "$tmp/statements"
    events generated "$tmp/statements" "$corpus/generated.json"
}

returns_stage() {
    decoder_corpus
    observed_sail
    rows "$tmp/codes" map "$corpus/keys.json" '"$c/{}"' c "$corpus/code.json"
    syntax expand "$tmp/codes" "$tmp/expanded"
    rows "$tmp/inputs" map "$corpus/keys.json" '["$!chain",["$"],"$l/{}",[["$!lines","$b/{}/2"],
        "$o/{@}","$c/{}",["$!lines","$e/{@}"]]]' l "$arm/offsets.json" b "$arm/callers.json" \
        o "$corpus/observed.json" c "$corpus/code.json" e "$tmp/expanded"
    rows "$tmp/functions" map "$arm/spans.json" '["$/0","$/1/0","$/1/1"]'
    proof_archive array "$tmp/inputs" "$tmp/functions" >"$tmp/request"
    proof_call "$tmp/audit" decoder_exits audit "$tmp/request" "$here/inner_events/events.json" "$arm/model.c"
    rows "$tmp/table" one '["$!pairs","$k","$a/0"]' k "$corpus/keys.json" a "$tmp/audit"
    table throws "$tmp/table"
    rows "$tmp/table" one '["$!pairs","$k","$a/1"]' k "$corpus/keys.json" a "$tmp/audit"
    table paths "$tmp/table"
    proof_json "$tmp/audit" /2 >"$tmp/graph"
    table graph "$tmp/graph"
    rows "$tmp/request" one '["$a/2",["$!flatten","$a/1"]]' a "$tmp/audit"
    return_rows "$tmp/request" "$tmp/count" "$data/ReturnRows.lean"
    local_modules local
    rows "$tmp/summary" one '["$!merge","$a/3",{"distinct":"$n"}]' a "$tmp/audit" n "$tmp/count"
    proof_json "$tmp/audit" /3/counts >"$tmp/counts"
    proof_json "$tmp/audit" /3/helpers >"$tmp/helpers"
    proof_reader json_rows
    echo "$("$reader" python "$tmp/counts") $("$reader" python "$tmp/helpers") $(cat "$tmp/count")"
    seal 1 '' <"$tmp/summary"
}

flow_stage() {
    decoder_corpus
    observed_c
    proof_pinned paths "$(option paths)" "$(pin paths)"
    syntax c "$corpus/target.json" "$tmp/scans"
    same_count "$parent/paths/events.json" "$corpus/keys.json" 'missing path events'
    rows "$tmp/labelled" map "$parent/paths/events.json" '"$"'
    rows "$tmp/inputs" map "$corpus/keys.json" '["$",["$!lines","$q/{@}/0"],
        ["$!each","$g/{@}",[["$/1","$/2"],"$q/{^@}/1/{/0}","$/0"]],
        "$e/{@}/0","$e/{@}/1","$c/{}"]' q "$tmp/scans" g "$corpus/generated.json" \
        e "$tmp/labelled" c "$corpus/code.json"
    proof_call "$tmp/audit" decoder_flow audit "$tmp/inputs"
    rows "$tmp/table" one '["$!pairs","$k","$a/0"]' k "$corpus/keys.json" a "$tmp/audit"
    table flow "$tmp/table"
    proof_json "$tmp/audit" /1 >"$tmp/totals"
    local_modules local
    rows "$tmp/summary" one '{"paths":"$p/paths/report","totals":"$t","controls":"$a/2"}' \
        p "$stages" t "$tmp/totals" a "$tmp/audit"
    proof_reader json_rows
    "$reader" counter "$tmp/totals"
    seal 1 '' <"$tmp/summary"
}

masks_stage() {
    proof_pinned requests "$(option requests)" "$(pin requests)"
    proof_pinned paths "$(option paths)" "$(pin paths)"
    proof_pinned replies "$(option operands)/replies" "$(pin replies)"
    reply_inputs
    proof_archive array "$parent/requests/requests.json" "$parent/paths/events.json" \
        "$parent/replies/sites.json" >"$tmp/request"
    text "$work/replies/c.json" /DecodeBitMasks >"$tmp/helper"
    proof_call "$tmp/transfers" mask_requests "$tmp/request" "$tmp/helper" \
        "$here/mask_requests/modes.json" "$here/mask_requests/MaskRows.lean.in"
    proof_split "$tmp/transfers" "$tmp/header" "$tmp/MaskRows.lean"
    reply_masks "$tmp/masks"
    holds 'paired helper semantics changed' '["$!equal","$m","$r/masks"]' m "$tmp/masks" \
        r "$parent/replies/report.json"
    rm -f "$parent/replies/"Execution[!R]*.lean "$parent/replies/ExecutionRepliesRows.lean"
    for name in requests paths replies; do shared "$name" 'changed common module'; done
    local_modules local
    cp "$tmp/MaskRows.lean" "$data"
    proof_json "$tmp/header" /0 >"$tmp/decoders"
    table decoders "$tmp/decoders"
    rows "$tmp/summary" one '{"requests":"$p/requests/report","paths":"$p/paths/report",
        "replies":"$p/replies/report","helper":"$m","transfers":"$h/0/#","consumers":30,
        "throws":"$h/2","assertions":"$h/3","mutations":"$h/1"}' p "$stages" m "$tmp/masks" h "$tmp/header"
    proof_reader json_rows
    "$reader" python "$tmp/masks"
    seal 1 '' <"$tmp/summary"
}

# expansion_sources OUTPUT selects the decoders that expand an immediate
# and checks their entry against the dispatch archive.
expansion_sources() {
    arm_shapes
    dispatch_parent
    immediate_sources
    text "$work/immediate/c.json" /UsingAArch32 >"$tmp/helper"
    grep -Fq 'sail_assert(zcbz3461, "src/v8_base.sail:4032.22-4032.23")' "$tmp/helper" ||
        proof_die 'wrong assertion'
    rows "$tmp/labels" one '["$!each",["$!keys","$e"],["$","$"]]' e "$parent/paths/events.json"
    pieces "$tmp/code" "$tmp/labels"
    holds 'unmatched generated expansion' '["$!every","$l",["$!any",
        ["$!has","$s/{/0}/2","AdvSIMDExpandImm("],
        ["$!not",["$!has","$c/{/0}","zAdvSIMDExpandImm("]]]]' \
        l "$tmp/labels" s "$arm/callers.json" c "$tmp/code"
    rows "$tmp/chosen" one '["$!each",["$!where","$l",["$!has","$s/{/0}/2","AdvSIMDExpandImm("]],"$/0"]' \
        l "$tmp/labels" s "$arm/callers.json"
    holds 'invalid header' '["$!every","$k",["$!all",["$!equal","$b/{}/slices","$f/{}/slices"],
        ["$!equal",["$!parameters","$","$c/{}"],
            ["$!join",", ",["$!each",["$!encode","$f/{}/args"],["$!text","uint64_t ","$"]]]]]]' \
        k "$tmp/chosen" b "$parent/dispatch/bindings.json" f "$arm/shapes.json" c "$tmp/code"
    rows "$1" table "$tmp/chosen" \
        '["$",["$s/{}/2","$c/{}",["$!pairs","$f/{}/args","$f/{}/slices"]]]' \
        s "$arm/callers.json" c "$tmp/code" f "$arm/shapes.json"
}

# request_module OUTPUT CALLS renders the helper requests.
request_module() {
    rows "$tmp/terms" one '["$!flatten","$c/*/5"]' c "$2"
    proof_call "$tmp/numbered" write_traces terms "$tmp/terms"
    proof_split "$tmp/numbered" "$tmp/keys" "$tmp/definitions"
    proof_archive array "$2" "$tmp/keys" >"$tmp/request"
    proof_call "$1" request_sites render "$tmp/request" "$tmp/definitions" \
        "$here/request_sites/RequestRows.lean.in"
}

expand_stage() {
    if given out; then given lean-bin || proof_die 'use --lean-bin with --out'
    else ! given lean-bin || proof_die 'use --lean-bin with --out'
    fi
    proof_pinned guarded "$(option guarded)" "$(pin guarded)"
    proof_pinned requests "$(option requests)" "$(pin requests)"
    proof_pinned paths "$(option paths)" "$(pin paths)"
    proof_pinned helpers "$(option operands)/helpers" "$(pin helpers)"
    for name in guarded requests paths helpers; do
        for module in "$parent/$name"/*.lean; do
            copy=$data/${module##*/}
            if [ -e "$copy" ]; then cmp -s "$module" "$copy" || proof_die "different ${module##*/}"
            else cp "$module" "$copy"
            fi
        done
    done
    proof_pinned operands "$(option root)/execution-operands" "$operands"
    cmp -s "$parent/operands/ExecutionOperands.lean" "$parent/helpers/ExecutionOperands.lean" ||
        proof_die 'other operands'
    request_module "$tmp/rendered" "$parent/requests/requests.json"
    proof_split "$tmp/rendered" "$tmp/header" "$tmp/module"
    cmp -s "$tmp/module" "$parent/requests/RequestRows.lean" || proof_die 'wrong requests module'
    expansion_sources "$tmp/records"
    rows "$tmp/request" one '{"guards":"$g","requests":"$r","events":"$e","positions":"$p","rules":"$u",
        "records":"$s"}' g "$parent/guarded/guards.json" r "$parent/requests/requests.json" \
        e "$parent/paths/events.json" p "$parent/helpers/positions.json" u "$parent/helpers/rules.json" \
        s "$tmp/records"
    proof_call "$tmp/expanded" expand_requests "$tmp/request" "$here/expand_requests/ExpandRows.lean.in"
    proof_split "$tmp/expanded" "$tmp/header" "$data/ExpandRows.lean"
    cp "$here/InnerExpand.lean" "$data"
    proof_json "$tmp/header" /0 >"$tmp/expansions"
    table expansions "$tmp/expansions"
    proof_json "$tmp/header" /1 >"$tmp/shapes"
    table shapes "$tmp/shapes"
    rows "$tmp/summary" one '{"model":"$p/formals/model","helpers":"$p/helpers/report",
        "paths":"$p/paths/report","requests":"$p/requests/report","guarded":"$p/guarded/report",
        "operands":"$p/operands/report","controls":"$h/2","calls":"$h/0/#","shapes":"$h/1/#",
        "a32":22,"a64":5}' p "$stages" h "$tmp/header"
    report compact validated audited 3 394 'different declaration inventory' <"$tmp/summary"
    echo "Checked 27 expansion requests, 81 edits and 394 proof dependencies. $(pin expand)"
}

# selector_batch DIRECTORY reads the vector length selectors of several
# decoders. `samples` holds [body, code, fields, pruned] rows. `records`
# receives [record, trace, left, right] rows.
selector_batch() {
    batch=$1
    rows "$batch/bodies" map "$batch/samples" '"$/0"'
    rows "$batch/fields" map "$batch/samples" '"$/2"'
    rows "$batch/pruned" one '["$!each",["$!where",["$!each","$s",["$@","$/3/#"]],["$!more","$/1",0]],"$/0"]' \
        s "$batch/samples"
    echo '{}' >"$batch/reduced"
    proof_archive compact "$batch/pruned" >"$batch/indices"
    indices=$(sed 's/[][]//g; s/,/ /g' "$batch/indices")
    for index in $indices; do
        rows "$batch/one" one "[\"\$s/$index/1\"]" s "$batch/samples"
        syntax prepare "$batch/one" "$batch/ready"
        rows "$batch/request" one '["$c/0",["$!lines","$r/0"]]' c "$batch/one" r "$batch/ready"
        selector reduce "$batch/request" "$batch/reply"
        proof_archive object "$index" "$batch/reply" >"$batch/entry"
        proof_archive overlay "$batch/reduced" "$batch/entry" >"$batch/next"
        mv "$batch/next" "$batch/reduced"
    done
    rows "$batch/codes" map "$batch/samples" '["$!default","$r/{@}/0","$/1"]' r "$batch/reduced"
    syntax sail "$batch/bodies" "$batch/paths"
    syntax c "$batch/codes" "$batch/scans"
    rows "$batch/request" map "$batch/samples" '[["$!statements","$/0"],
        ["$!default","$p/{@}/1/#calls/*/0",[]],["$!lines","$c/{@}/0"],"$c/{@}/1","$/3/#",
        ["$!default","$r/{@}/1",[]],["$!count","$t/{@}","zCurrentVL_read(UNIT);"],
        ["$!count","$t/{@}","zCurrentSVL_read(UNIT);"],["$!at",["$!lines",["$!strip","$/0"]],"/0"]]' \
        p "$batch/paths" c "$batch/scans" r "$batch/reduced" t "$batch/codes"
    rows "$batch/messages" map "$batch/request" \
        '["$/0","$/1","$/2","$/3","$/4","$/5",["$/6","$/7","$/8"]]'
    selector records "$batch/messages" "$batch/found"
    same_count "$batch/found" "$batch/samples" 'missing selector record'
    selector_history
}

# selector_history adds the origin of every computed length. A length that
# is read directly from VL or SVL has none.
selector_history() {
    decoder_bindings "$batch"
    rows "$batch/open" one '["$!each",["$!where",["$!each","$f",["$@","$/0/mode"]],
        ["$!not",["$!in","$/1",["VL","SVL"]]]],["$/0","$/1",["$!if",["$!equal","$/1","insert"],"idxdsize",
            "$f/{/0}/0/source/key"]]]' f "$batch/found"
    rows "$batch/writes" map "$batch/open" '["$w/{/0}","$f/{/0}","$s/{/0}/2","$s/{/0}/1","$p/{/0}/1",
        [["$/2",["$!encode","$/2"],"$p/{/0}/1/#calls/0/1","$t/{/0}/3/0",
            ["$/2",["$!encode","$/2"],"int","int64_t"]]]]' \
        w "$batch/flows" f "$batch/fields" s "$batch/sails" p "$batch/paths" t "$batch/targets"
    echo '{}' >"$tmp/tags"
    conditions writes "$batch/writes" "$batch/resolved" "$tmp/tags"
    rows "$batch/histories" one '["$!each","$r",["$/0/1","$/0/2"]]' r "$batch/resolved"
    if [ "$(proof_archive count "$batch/histories")" = 0 ]; then echo '[]' >"$batch/traces"
    else projections "$batch/histories" "$batch/traces"
    fi
    : >"$batch/origins.lines"
    total=$(proof_archive count "$batch/open")
    item=0
    while [ "$item" -lt "$total" ]; do
        index=$(proof_json "$batch/open" "/$item/0")
        kind=$(text "$batch/open" "/$item/1")
        if [ "$kind" = insert ]; then insertion "$item" "$index"; else origin_history "$item" "$index"; fi
        selector history "$batch/request" "$batch/reply"
        cat "$batch/reply" >>"$batch/origins.lines"
        item=$((item + 1))
    done
    if [ "$total" = 0 ]; then echo '[]' >"$batch/origins"
    else rows "$batch/origins" unlines "$batch/origins.lines"
    fi
    rows "$batch/table" one '["$!object",["$!each","$o",[["$!text","$/0"],"$r/{@}"]]]' \
        o "$batch/open" r "$batch/origins"
    rows "$batch/records" map "$batch/found" '[["$!merge","$/0",{"origin":["$!default","$o/{@}/1",null]}],
        ["$!default","$o/{@}/0",null],"$/2","$/3"]' o "$batch/table"
}

origin_history() {
    rows "$batch/request" one "[\"\$!with\",[\"\$f/$2\",\"\$t/$2/0/{f/$2/1}\",\"\$t/$2/0/{f/$2/1}/#\"],
        [\"\$!if\",[\"\$!equal\",\"\$/2\",1],[\"\$o/$1/1\",\"\$o/$1/2\",[\"\$!encode\",\"\$o/$1/2\"],\"\$/0/1\",
            \"\$/0/0/emitted/at\",\"\$/0/0/source/at\",\"\$/0/0/gated\",
            [\"\$!each\",\"\$r/$1/0/0\",[\"\$/1\",\"\$/2\",\"\$/4\"]],
            [\"\$/1/0/1\",\"\$/1/0/2\",\"\$/1/0/0\"],[\"\$!default\",\"\$s/$2/3/{o/$1/2}/#\",0],
            [\"\$!any\",[\"\$!has\",\"\$c/$2/0\",[\"\$!text\",\"&\",[\"\$!encode\",\"\$o/$1/2\"]]]],
            \"\$p/$1/0\",\"\$p/$1/1\"],\"\$refused/\"]]" \
        f "$batch/found" t "$batch/targets" o "$batch/open" r "$batch/resolved" s "$batch/sails" \
        c "$batch/scans" p "$batch/traces"
}

insertion() {
    proof_json "$batch/bodies" "/$2" >"$batch/body"
    proof_json "$batch/codes" "/$2" >"$batch/code"
    scalar_guard imm5 "$batch/body" "$batch/code" false "$batch/guard"
    rows "$batch/request" one "[[\"insert\",\"\$w/$2\",[[\"zesizze\",\"\$f/$2/0/emitted/at\"]]]]" \
        w "$batch/flows" f "$batch/found"
    conditions trees "$batch/request" "$batch/trees"
    for width in size esize; do
        holds "unresolved source operand $width" \
            "[\"\$!not\",[\"\$!equal\",[\"\$!default\",\"\$s/$2/6/$width\",null],null]]" s "$batch/sails"
    done
    rows "$batch/request" one "[\"insert\",\"\$f/$2/zimm4\",\"\$f/$2/zimm5\",\"\$g/2\",\"\$s/$2/6/size\",
        \"\$s/$2/6/esize\",\"\$t/0/0\",\"\$r/$1/0/1\"]" f "$batch/fields" g "$batch/guard" \
        s "$batch/sails" t "$batch/trees" r "$batch/resolved"
}

# selector_helpers OUTPUT compares the C helpers that read a vector length
# with their templates and prints their digests.
selector_helpers() {
    proof_call "$tmp/inventory" flag_group features "$arm/text"
    proof_call "$tmp/current" flag_group current "$arm/text" "$tmp/inventory"
    proof_archive strings "$arm/text" >"$tmp/whole"
    rows "$tmp/low" one '["$!where","$g/sail",["$!starts","$","function LowestSetBit "]]' \
        g "$here/scalar_forms/guards.json"
    holds 'SME or scan binding' '["$!all",["$!equal","$i/2/HaveSME",233],
        ["$!equal",["$!count","$w/0","$l/0"],1]]' i "$tmp/inventory" w "$tmp/whole" l "$tmp/low"
    proof_json "$tmp/inventory" /2 >"$tmp/wrappers"
    rows "$tmp/features" map "$tmp/wrappers" '"$/0"'
    echo '[["zCurrentVL_read","zCurrentVL_read"],["zHaveSME","zHaveSME"],["zLowestSetBit","zLowestSetBit"]]' \
        >"$tmp/labels"
    pieces "$tmp/helpers" "$tmp/labels"
    printf '%s' "$(proof_archive count "$tmp/features")" >"$tmp/number.zCurrentVL_read"
    rows "$tmp/number" one '["$!position","$f","HaveSME"]' f "$tmp/features"
    printf '%s' "$(cat "$tmp/number")" >"$tmp/number.zHaveSME"
    for name in zCurrentVL_read zHaveSME; do
        proof_call "$tmp/expected" flag_group template "$tmp/inventory" "$tmp/number.$name"
        text "$tmp/helpers" "/$name" >"$tmp/actual"
        same_text "$tmp/expected" "$tmp/actual"
    done
    scan_template zLowestSetBit "$tmp/expected"
    text "$tmp/helpers" /zLowestSetBit >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
    rows "$1" one '["$!object",["$!each",["$!entries","$h"],["$/0",["$!digest","$/1"]]]]' h "$tmp/helpers"
}

# selector_controls OUTPUT DIRECTORY changes one sample of each kind of
# length at a time. Every change must be refused, and the unchanged
# samples must pass the same comparison.
selector_controls() {
    rows "$tmp/modes" one '["$!chain",["$!each","$r",["$/0/mode","$@"]],
        ["$!each",["$!where",["$!each","$r",["$/0/gated","$@"]],"$/0"],["gated","$/1"]]]' r "$2/records"
    rows "$2/chosen" one '["$!object",["$!each",["$!entries",["$!group","$m"]],["$/0","$s/{/1/0}"]]]' \
        m "$tmp/modes" s "$2/samples"
    proof_archive array "$2/chosen" "$here/length_selectors/edits.json" >"$tmp/request"
    selector mutations "$tmp/request" "$2/edits"
    mkdir "$2/edit"
    rows "$2/edit/samples" one '["$!each",["$!entries","$s"],"$/1"]' s "$2/chosen"
    (selector_batch "$2/edit")
    total=$(proof_archive count "$2/edits")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        rm -rf "$2/edit"
        mkdir "$2/edit"
        rows "$2/edit/samples" one "[\"\$!with\",[\"\$e/$edit\",\"\$s/{e/$edit/1}\"],
            [[\"\$!each\",\"\$/1\",[\"\$!if\",[\"\$!equal\",\"\$@\",\"\$^/0/2\"],\"\$^/0/3\",\"\$\"]]]]" \
            e "$2/edits" s "$2/chosen"
        proof_attempt selector_batch "$2/edit"
        [ "$status" != 0 ] || proof_die "accepted change $(text "$2/edits" "/$edit/0")"
        edit=$((edit + 1))
    done
    rows "$1" map "$2/edits" '"$/0"'
}

# length_tables writes the vector length selectors of all decoders with
# more than one call, and their modules, to $data. The statistics are left
# in $work/lengths/statistics.
length_tables() {
    [ -d "$parent/sites" ] || proof_pinned sites "$(option operands)/sites" "$(pin sites)"
    holds 'wrong site parent' '["$!all",["$!equal","$r/model","$p/formals/model"],
        ["$!equal","$r/signatures","$p/formals/report"]]' r "$parent/sites/report.json" p "$stages"
    lengths=$work/lengths
    mkdir "$lengths"
    rows "$lengths/offsets" one '["$!object",["$!each",
        ["$!where",["$!each","$l",["$@","$"]],["$!equal","$/1/1",0]],["$/1/0","$/0"]]]' \
        l "$parent/sites/labels.json"
    holds 'site count' '["$!equal",[11235,11235,3909],["$l/#","$s/#",["$!size",["$!keys","$o"]]]]' \
        l "$parent/sites/labels.json" s "$parent/sites/sites.json" o "$lengths/offsets"
    formals_parent
    dispatch_parent
    [ -d "$parent/dimensions" ] ||
        proof_pinned dimensions "$(option root)/execution-dimensions" "$(pin dimensions)"
    arm_shapes
    selector_helpers "$lengths/helpers"
    rows "$lengths/keys" one '["$!each",["$!where",["$!entries","$s"],["$!more","$/1/calls/#",1]],"$/0"]' \
        s "$parent/formals/sites.json"
    rows "$tmp/labels" map "$lengths/keys" '["$","$"]'
    pieces "$lengths/code" "$tmp/labels"
    rows "$lengths/samples" map "$lengths/keys" '["$b/{}/2","$c/{}",
        ["$!pairs",["$!encode","$f/{}/args"],"$d/{}/slices"],"$s/{}/pruned"]' b "$arm/callers.json" \
        c "$lengths/code" f "$arm/shapes.json" d "$parent/dispatch/bindings.json" \
        s "$parent/formals/sites.json"
    total=$(proof_archive count "$lengths/keys")
    first=0
    while [ "$first" -lt "$total" ]; do
        part=$lengths/part.$(printf '%06d' "$first")
        mkdir "$part"
        rows "$part/samples" slice "$lengths/samples" "$first" 128
        selector_batch "$part"
        first=$((first + 128))
        total=$(proof_archive count "$lengths/keys")
    done
    rows "$lengths/records" gather "$lengths"/part.*/records
    rows "$tmp/codes" map "$lengths/samples" '"$/1"'
    syntax prepare "$tmp/codes" "$tmp/prepared"
    rows "$lengths/inventory" map "$lengths/keys" '["$","$s/{}/target","$s/{}/calls","$s/{}/pruned",
        "$b/{}/0","$b/{}/1",["$!shape","$f/{}/args"],"$f/{}/pattern",["$!encode","$f/{}/args"],
        "$f/{}/slices","$d/{}/slices",["$!parameters","$","$c/{}"],["$!calls","$c/{}"],"$o/{}","$r/{@}/0",
        ["$!where",["$!each",["$!statements","$b/{}/2"],["$@","$"]],["$!has","$/1","assert("]],
        ["$!each",["$!where",["$!each",["$!lines","$q/{@}"],["$@","$"]],["$!has","$/1","sail_assert("]],
            ["$/0",["$!has","$/1","sail_assert(false,"]]],
        "$r/{@}/2","$r/{@}/3","$r/{@}/1"]' s "$parent/formals/sites.json" b "$arm/callers.json" \
        f "$arm/shapes.json" d "$parent/dispatch/bindings.json" c "$lengths/code" \
        o "$lengths/offsets" r "$lengths/records" q "$tmp/prepared"
    proof_archive array "$parent/sites/labels.json" "$parent/sites/sites.json" "$lengths/inventory" \
        >"$tmp/request"
    selector inventory "$tmp/request" "$lengths/found"
    holds 'multiple call inventory' '["$!all",["$!equal",["$k/#","$f/2/#"],[1769,9095]],
        ["$!every",["$!keys","$d"],["$!in","$","$k"]],
        ["$!equal",["$!size",["$!where",["$!values","$s"],["$!equal","$/calls/#",1]]],2140]]' \
        k "$lengths/keys" f "$lengths/found" d "$parent/dimensions/dimensions.json" \
        s "$parent/formals/sites.json"
    holds 'selector assertions' '["$!equal",["$f/4/#","$f/5/#"],[75,58]]' f "$lengths/found"
    selector_controls "$lengths/controls" "$lengths"
    proof_json "$lengths/found" /1 >"$tmp/tagged"
    proof_call "$tmp/checker" write_traces selectors "$tmp/tagged"
    proof_split "$tmp/checker" "$lengths/ids" "$data/InnerLengthRows.lean"
    holds 'missing selector program' '["$!equal",["$i/#","$f/0/#"],["$k/#","$k/#"]]' \
        i "$lengths/ids" f "$lengths/found" k "$lengths/keys"
    rows "$tmp/paths" table "$lengths/keys" '["$",["$!merge","$r/{@}/0",{"offset":"$f/0/{@}/0",
        "target":"$f/0/{@}/1","count":"$f/0/{@}/2","program":"$i/{@}","inventory_index":"$@"}]]' \
        r "$lengths/records" f "$lengths/found" i "$lengths/ids"
    table paths "$tmp/paths"
    for part in 2:positions 3:arms 4:assertions 5:unreachable; do
        proof_json "$lengths/found" "/${part%:*}" >"$tmp/${part#*:}"
        table "${part#*:}" "$tmp/${part#*:}"
    done
    proof_json "$stages" /lengths/parents >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    from=sites
    while read -r name; do modules_of "$name"; done <"$tmp/names"
    cp "$here/InnerLengths.lean" "$data"
    rows "$lengths/statistics" one '{"model":"$p/formals/model","signatures":"$p/formals/report",
        "formals":"$p/formals/dispatch","dimensions":"$p/dimensions/report","sites":"$p/sites/report",
        "decoders":"$r/#","calls":"$f/2/#",
        "sizes":["$!tally",["$!each","$r",["$!text","$/0/c_calls/#"]]],
        "modes":["$!tally","$r/*/0/mode"],"helpers":"$h","controls":"$c",
        "fallback":["$!tally",["$!flatten","$r/*/0/fallbacks/*/2"]],
        "programs":["$!size",["$!set",["$!each","$i",["$!text","$"]]]],
        "prior_dimensions":["$!size",["$!keys","$d"]],
        "source_assertions":["$!sum","$r/*/0/source_assertions/#"],
        "transfers":["$!sum","$r/*/0/transfers/#"],"skipped":["$!sum","$r/*/0/skipped/#"],
        "source_calls":["$!sum","$r/*/0/source_calls/#"],"c_calls":["$!sum","$r/*/0/c_calls/#"]}' \
        p "$stages" r "$lengths/records" f "$lengths/found" h "$lengths/helpers" c "$lengths/controls" \
        i "$lengths/ids" d "$parent/dimensions/dimensions.json"
}

lengths_stage() {
    length_tables
    report pretty:sizes verified audited 1 <"$lengths/statistics"
    echo "Verified selectors for 9,095 static calls in 1,769 decoders. $(pin lengths)"
}

# same_archive REASON DIRECTORY PARENT compares every file but the report.
same_archive() {
    (cd "$2" && find . -type f ! -name report.json | sort) >"$tmp/built"
    (cd "$3" && find . -type f ! -name report.json | sort) >"$tmp/issued"
    cmp -s "$tmp/built" "$tmp/issued" || proof_die "$1"
    while read -r name; do cmp -s "$2/$name" "$3/$name" || proof_die "$1"; done <"$tmp/built"
}

# The signature archive is rebuilt from the packet and the C model and
# must equal the issued one.
formals_replay() {
    rm -rf "$work/formals"
    signature_archive execution "$(option arm)/compiler/fixed/arm-v9.4-a/c/armv9.c" "$work/formals" &&
        proof_archive publish archive "$(option arm)/compiler/execution-formals" "$work/formals" \
            "$signatures" partial >/dev/null
}

# The join rebuilds both input projections and requires identical bytes.
join_stage() {
    proof_pinned sites "$(option operands)/sites" "$(pin sites)"
    proof_pinned lengths "$(option lengths)" "$(pin lengths)"
    holds 'incompatible parents' '["$!all",["$!equal","$s/model","$p/formals/model"],
        ["$!equal","$l/model","$p/formals/model"],["$!equal","$l/sites","$p/sites/report"],
        ["$!equal","$s/signatures","$p/formals/report"],["$!equal","$l/signatures","$p/formals/report"]]' \
        s "$parent/sites/report.json" l "$parent/lengths/report.json" p "$stages"
    formals_parent
    formals_replay || proof_die 'site projection'
    final=$data
    data=$work/again
    mkdir "$data"
    site_tables
    same_archive 'operand projection' "$data" "$parent/sites"
    rm -rf "$data"
    mkdir "$data"
    length_tables
    same_archive 'length projection' "$data" "$parent/lengths"
    proof_logs "$parent/lengths/report.json" "$data" "$work/recorded"
    proof_json "$parent/lengths/report.json" /logs >"$tmp/logs.json"
    proof_archive modules "$data" >"$tmp/modules.json"
    proof_call "$tmp/audited.json" dispatch_links verified "$tmp/modules.json" "$tmp/logs.json"
    proof_archive seal pretty:sizes "$data" "$lengths/statistics" logs "$tmp/logs.json" \
        audited "$tmp/audited.json" >/dev/null || exit 1
    cmp -s "$data/report.json" "$parent/lengths/report.json" || proof_die 'length projection'
    data=$final
    shared lengths 'unequal imported proofs'
    shared sites 'unequal imported proofs'
    proof_archive array "$parent/formals/sites.json" "$parent/sites/labels.json" \
        "$parent/sites/sites.json" "$parent/lengths/paths.json" "$parent/lengths/arms.json" \
        "$parent/lengths/positions.json" >"$tmp/request"
    proof_call "$tmp/joined" decoder_join "$tmp/request" "$here/decoder_join/InnerJoinRows.lean.in"
    proof_split "$tmp/joined" "$tmp/header" "$data/InnerJoinRows.lean"
    cp "$here/InnerJoin.lean" "$here/InnerJoinIndex.lean" "$data"
    proof_json "$tmp/header" /0 >"$tmp/headers"
    table headers "$tmp/headers"
    table labels "$parent/sites/labels.json"
    table sites "$parent/sites/sites.json"
    rows "$tmp/summary" one '{"model":"$p/formals/model","parents":{"sites":"$p/sites/report",
        "lengths":"$p/lengths/report"},"signatures":"$p/formals/report","controls":"$h/1",
        "calls":"$l/#","decoders":"$h/0/#",
        "sites_by_size":["$!tally",["$!each","$h/0",["$!text","$/3"]]],
        "gated_decoders":"$h/2","gated_calls":"$h/3","source_slots":"$h/4","c_slots":"$h/5"}' \
        p "$stages" h "$tmp/header" l "$parent/sites/labels.json"
    style=compact:sites_by_size
    seal 1 '' <"$tmp/summary"
    echo 'Joined 3,909 decoders to 11,235 execution sites.'
}

# return_observation earlier|transfers CODE OUTPUT reads the exits of one
# C body, given as an array with one string.
return_observation() {
    syntax expand "$2" "$tmp/expanded"
    lines_of "$tmp/expanded" "$tmp/statements"
    proof_call "$tmp/observed" decoder_exits "$1" "$tmp/statements"
    proof_json "$tmp/observed" /0 >"$3"
}

# enumeration NAME SAIL prints the constructors that both languages share.
enumeration() {
    printf '["%s"]' "$1" >"$tmp/type"
    proof_call "$tmp/enum" execution_abi enums "$tmp/type" "$2" "$arm/model.c"
    proof_json "$tmp/enum" "/$1"
}

# path_inputs reads the corpus for the lexical paths and writes the C
# constructors to $corpus/tags.
path_inputs() {
    decoder_corpus
    observed_sail
    observed_c
    write_feature "$arm/src/impdefs.sail"
    echo '[["end","zEndOfInstruction"],["fail","zUnreachable"],["setter","zSetBTypeCompatible"]]' \
        >"$tmp/labels"
    pieces "$tmp/ends" "$tmp/labels"
    rows "$tmp/end" one '["$e/end"]' e "$tmp/ends"
    return_observation earlier "$tmp/end" "$tmp/earlier"
    rows "$tmp/definitions" one '["$o",["$!at",["$!lines","$x/0"],"/6"],"$e/fail","$e/setter"]' \
        o "$tmp/earlier" x "$tmp/expanded" e "$tmp/ends"
    proof_call "$tmp/special" decoder_paths special "$tmp/definitions" "$arm/text" \
        "$arm/src/builtins.sail" "$arm/src/v8_base.sail"
    proof_json "$parent/formals/report.json" /enums >"$tmp/enums"
    for name in Constraint SecurityState Feature; do
        enumeration "$name" "$arm/src/v8_base.sail" >"$tmp/members"
        proof_archive object "$name" "$tmp/members" >"$tmp/member"
        proof_archive overlay "$tmp/enums" "$tmp/member" >"$tmp/overlaid"
        mv "$tmp/overlaid" "$tmp/enums"
    done
    constructors "$tmp/enums" "$corpus/tags" 'ambiguous constructor'
    proof_pinned lengths "$(option lengths)" "$(pin lengths)"
    proof_pinned returns "$(option returns)" "$(pin returns)"
    rows "$tmp/labelled" one '["$!pairs","$k","$o"]' k "$corpus/keys.json" o "$corpus/observed.json"
    rows "$tmp/arms" map "$tmp/labelled" '"$"'
    proof_call "$corpus/erased" decoder_exits flags "$tmp/arms" "$here/inner_events/events.json"
    same_count "$corpus/erased" "$corpus/keys.json" 'missing erased arms'
}

# aligned_events DIRECTORY pairs the live source events with the C
# positions that resolve their predicates. The directory holds parallel
# arrays: keys, observed, erased, generated and scans. The result is pairs.
insert=zdecode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert
aligned_events() {
    holds 'missing erased arms' '["$!every",["$!each","$o",["$/#","$e/{@}/#"]],["$!equal","$/0","$/1"]]' \
        o "$1/observed" e "$1/erased"
    rows "$1/live" map "$1/keys" '["$!with",[["$!equal","$","'"$insert"'"],
            ["$!if",["$!more","$o/{@}/#",0],["$!at","$o/{@}",["$!text","/",["$!minus","$o/{@}/#",1],"/2"]],null]],
        ["$!each",["$!where",["$!each","$o/{@}",["$","$e/{^@}/{@}"]],["$!not","$/1"]],
            ["$/0/0","$/0/1","$/0/2",["$!all","$^/0",["$!equal","$/0/2","$^/1"]]]]]' \
        o "$1/observed" e "$1/erased"
    holds 'erased fallback cases' '["$!every",["$!flatten","$l"],["$!any",["$!not","$/3"],
        ["$!equal",["$!each",["$!where",["$!rest","$/1",["$!minus","$/1/#",2]],["$!not","$/2"]],"$/0"],
            [["esize","128"],["esize","256"]]]]]' l "$1/live"
    holds 'unpaired decoder event' '["$!all",["$!equal","$l/#","$g/#"],
        ["$!every",["$!each","$l",["$/#","$g/{@}/#"]],["$!equal","$/0","$/1"]]]' \
        l "$1/live" g "$1/generated"
    rows "$1/guarded" map "$1/generated" \
        '["$!each","$",[["$/1","$/2"],"$s/{^@}/1/{/0}","$/0"]]' s "$1/scans"
    rows "$1/pairs" map "$1/live" '["$!each","$",[
        ["$/0",["$!if","$/3",["$!first","$/1",["$!minus","$/1/#",2]],"$/1"],"$/2"],"$g/{^@}/{@}"]]' \
        g "$1/guarded"
}

# lexical_batch FIRST COUNT cuts a batch of the corpus into $batch and
# reads its lexical paths and assignments. `contexts` receives the C
# assignments, bit fields, Sail bindings and paths of each decoder.
lexical_batch() {
    batch=$work/batch
    rm -rf "$batch"
    mkdir "$batch"
    for part in keys:keys.json bodies:source.json codes:target.json fields:fields.json \
        observed:observed.json erased:erased generated:generated.json; do
        rows "$batch/${part%:*}" slice "$corpus/${part#*:}" "$1" "$2"
    done
    lexical_contexts "$batch" predicate
}

# changed_paths replaces the test of a feature in one decoder and compares
# the first event of both languages again.
changed_paths() {
    rm -rf "$work/branch"
    mkdir "$work/branch"
    rows "$work/branch/keys" one '["zdecode_ABS_Z_P_Z__"]'
    rows "$tmp/chosen" one '["$!position","$k","zdecode_ABS_Z_P_Z__"]' k "$corpus/keys.json"
    at=$(cat "$tmp/chosen")
    rows "$work/branch/bodies" one '["$b/zdecode_ABS_Z_P_Z__/2"]' b "$arm/callers.json"
    rows "$work/branch/codes" one \
        '[["$!replace-all","$c/zdecode_ABS_Z_P_Z__","zHaveSME(UNIT)","'"$1"'"]]' c "$corpus/code.json"
    for part in fields:fields.json observed:observed.json erased:erased; do
        rows "$work/branch/${part%:*}" slice "$corpus/${part#*:}" "$at" 1
    done
    lexical_contexts "$work/branch"
    rows "$tmp/statements" map "$work/branch/scans" '["$!lines","$/0"]'
    events generated "$tmp/statements" "$work/branch/generated"
    aligned_events "$work/branch"
    rows "$work/branch/request" one '[["$!chain","$c/0",[["$!first","$p/0",1]]]]' \
        c "$work/branch/contexts" p "$work/branch/pairs"
    conditions aligned "$work/branch/request" "$work/branch/reply"
}

changed_transfer() {
    return_observation transfers "$1" "$tmp/transfer"
    call_status=0
    cmp -s "$tmp/transfer" "$tmp/original" || call_status=$?
    [ "$call_status" -le 1 ] || proof_fail 'cannot compare the transfers'
    [ "$call_status" = 0 ] || proof_die 'changed transfer'
}

path_controls() {
    : >"$tmp/rejected"
    rows "$tmp/candidates" one '["$!each",["$!where","$k",["$!all",
        ["$!has","$b/{}/2","throw(Error_See(\""],["$!has","$c/{}","if (have_exception)"],
        ["$!has","$c/{}","zError_See(&"]]],"$c/{}"]' k "$corpus/keys.json" b "$arm/callers.json" \
        c "$corpus/code.json"
    rows "$tmp/transfer.code" one '["$c/0"]' c "$tmp/candidates"
    return_observation transfers "$tmp/transfer.code" "$tmp/original"
    proof_json "$work/plan.json" /controls >"$tmp/edits"
    total=$(proof_archive count "$tmp/edits")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        holds 'no such transfer' "[\"\$!has\",\"\$c/0\",\"\$e/$edit/0\"]" c "$tmp/transfer.code" \
            e "$tmp/edits"
        rows "$tmp/transfer.changed" one "[[\"\$!replace\",\"\$c/0\",\"\$e/$edit/0\",\"\$e/$edit/1\"]]" \
            c "$tmp/transfer.code" e "$tmp/edits"
        reject "$(text "$tmp/edits" "/$edit/0")" changed_transfer "$tmp/transfer.changed"
        edit=$((edit + 1))
    done
    changed_paths 'zHaveSME(UNIT)'
    reject 'feature operand' changed_paths 'zHaveSVE(UNIT)'
    echo 'function HaveFP16Ext() = false' >"$tmp/impdefs"
    reject FP16 write_feature "$tmp/impdefs"
    echo '["0b00","0b01","0b11"]' >"$tmp/patterns"
    reject 'non-covering cases' coverage "$tmp/patterns"
    proof_archive strings "$tmp/rejected" >"$tmp/lines"
    rows "$1" one '["$!lines","$r/0"]' r "$tmp/lines"
}

# paths_stage pairs every event of a decoder with its C position and
# resolves the conditions on both paths.
paths_stage() {
    path_inputs
    rows "$work/checks" one '["$!group",["$!each",["$!where","$a",["$!equal","$/1","$/3"]],
        ["$/0",["$/1","$/2"]]]]' a "$parent/lengths/assertions.json"
    rows "$work/defaults" one '["$!group","$u"]' u "$parent/lengths/unreachable.json"
    holds 'selector assertions' '["$!equal",[["$!sum","$c/*/#"],["$!sum","$d/*/#"]],[75,58]]' \
        c "$work/checks" d "$work/defaults"
    rows "$work/found" map "$parent/lengths/paths.json" \
        '["$/0",["$/1/offset","$/1/gated","$/1/count","$/1/guards"]]'
    rows "$work/selection" one '["$!object","$f"]' f "$work/found"
    total=$(proof_archive count "$corpus/keys.json")
    mkdir "$work/messages"
    first=0
    while [ "$first" -lt "$total" ]; do
        lexical_batch "$first" 96
        aligned_events "$batch"
        rows "$batch/records" map "$batch/contexts" '["$!chain","$",["$p/{@}"]]' p "$batch/pairs"
        conditions projection "$batch/records" "$batch/details" "$corpus/tags"
        holds 'missing path detail' '["$!equal","$p/*/#","$d/*/#"]' p "$batch/pairs" d "$batch/details"
        rows "$work/messages/$(printf '%06d' "$first")" map "$batch/keys" '["$",
            ["$!with",["$!split","execute_","$b/{@}"],["$!if",["$!more","$/#",1],["$!join","\n",
                ["$!rest",["$!split","\n",["$!at","$",["$!text","/",["$!minus","$/#",1]]]],1]],"$refused/"]],
            ["$!default","$s/{}",null],"$t/{}",
            ["$!each","$p/{@}",["$/0/0/0","$/0/0/1","$/0/2","$/0/1","$/1/0/0","$/1/0/1","$/1/2","$/1/1",
                "$d/{^@}/{@}"]],["$!default","$c/{}",[]],["$!default","$u/{}",[]]]' \
            b "$batch/bodies" s "$work/selection" t "$parent/returns/throws.json" p "$batch/pairs" \
            d "$batch/details" c "$work/checks" u "$work/defaults"
        total=$(proof_archive count "$corpus/keys.json")
        first=$((first + 96))
    done
    rows "$tmp/inputs" gather "$work/messages"/*
    proof_call "$tmp/audit" decoder_paths all "$tmp/inputs" "$here/inner_events/events.json"
    rows "$tmp/request" one '"$a/*/0"' a "$tmp/audit"
    proof_call "$tmp/rendered" write_traces paths "$tmp/request"
    proof_split "$tmp/rendered" "$tmp/expressions" "$data/PathRows.lean"
    proof_archive array "$corpus/keys.json" "$tmp/audit" "$tmp/expressions" >"$tmp/request"
    proof_call "$tmp/tables" decoder_paths table "$tmp/request"
    proof_archive array "$tmp/tables" >"$tmp/whole"
    proof_archive tables "$tmp/whole" /0 "$data" >/dev/null
    contract "$tmp/oracles" "$tmp/expressions"
    path_controls "$tmp/mutations"
    from=lengths
    for module in "$parent/lengths"/*.lean; do
        name=${module##*/}
        modules_of "${name%.lean}"
    done
    cp "$here/InnerPaths.lean" "$data/"
    rows "$tmp/totals" one '["$!counts",["$!flatten","$i/*/4/*/0"]]' i "$tmp/inputs"
    rows "$tmp/summary" one '{"totals":["$!object","$t"],"expressions":"$e/#","oracles":"$o",
        "erasures":["$!tally",["$!flatten","$a/*/1/1/*/0"]],"returns":"$p/returns/report",
        "lengths":"$p/lengths/report","mutations":"$m"}' t "$tmp/totals" e "$tmp/expressions" \
        o "$tmp/oracles" a "$tmp/audit" p "$stages" m "$tmp/mutations"
    proof_reader json_rows
    echo "$("$reader" counter "$tmp/totals") $(proof_archive count "$tmp/expressions")"
    seal 1 '' <"$tmp/summary"
}

# contract OUTPUT TERMS lists the choices that a set of terms leaves open.
contract() {
    proof_archive array "$2" >"$tmp/request"
    proof_call "$tmp/contract" write_traces contracts "$tmp/request"
    [ "$(proof_archive count "$tmp/contract")" = 1 ] || proof_die 'missing reply inventory'
    rows "$1" one '["$!sort","$c/0"]' c "$tmp/contract"
}

observation() { mode=$1; output=$2; shift 2; proof_call "$output" observations "$mode" "$@"; }

# observation_gate CODE OUTPUT reads the guard of the MOPS check. CODE is an
# array with one C body.
observation_gate() {
    rm -rf "$work/gate"
    mkdir "$work/gate"
    syntax c "$1" "$work/gate/scans"
    rows "$tmp/request" one '[["$c/0/0",{}]]' c "$work/gate/scans"
    operand_rows target "$tmp/request" "$work/gate/targets"
    rows "$work/gate/flow" one '[{},["$!object",["$!each",["$!entries","$t/0/0"],["$/0",["$/1",
        ["$!default","$t/0/1/{/0}",[]],["$!default","$t/0/2/{/0}",[]]]]]],"$c/0/1",
        ["$!lines","$c/0/0"]]' t "$work/gate/targets" c "$work/gate/scans"
    rows "$tmp/statements" one '["$f/3"]' f "$work/gate/flow"
    events generated "$tmp/statements" "$work/gate/generated"
    rows "$work/gate/events" one '["$!each",["$!rest","$g/0",1],["$!if",
        ["$!equal","$f/2/{/0}/#",1],["$/1","$/2","$f/2/{/0}/0/2",["$f/2/{/0}/0/0","$f/2/{/0}/0/1"]],
        "$refused/"]]' g "$work/gate/generated" f "$work/gate/flow"
    rows "$tmp/request" one '[["mops","$f","$e/*/3"]]' f "$work/gate/flow" e "$work/gate/events"
    conditions compiled "$tmp/request" "$work/gate/terms"
    return_observation earlier "$1" "$work/gate/exits"
    rows "$tmp/request" one '["$x",["$!if",["$!equal","$e/#","$t/0/#"],
        ["$!each","$e",["$/0","$/1","$/2","$t/0/{@}"]],"$refused/"]]' x "$work/gate/exits" \
        e "$work/gate/events" t "$work/gate/terms"
    text "$1" /0 >"$tmp/gate.c"
    observation gate "$2" "$tmp/request" "$arm/src/v8_base.sail" "$tmp/gate.c"
}

# observe_stage names the feature and trap reads that the paths left open.
observe_stage() {
    proof_pinned paths "$(option paths)" "$(pin paths)"
    arm_inputs
    arm_model
    proof_call "$tmp/inventory" flag_group features "$arm/text"
    proof_call "$tmp/current" flag_group current "$arm/text" "$tmp/inventory"
    proof_call "$tmp/bodies" flag_group storage "$tmp/inventory" "$arm/model.c"
    proof_call "$tmp/valid" flag_group validate "$tmp/inventory" "$tmp/bodies"
    enumeration Constraint "$arm/text" >"$tmp/constraints"
    fields=$here/observations/fields.json
    rows "$tmp/labels" one '["$!chain",["$!each",["zundefined_Constraint","z__UNKNOWN_Constraint",
        "zConstrainUnpredictable","zCheckMOPSEnabled"],["$","$"]],["$!each","$f",
        [["$!text","$/0"," ","$/1"],["$!text","z_get_","$/0","_Type_","$/1"]]]]' f "$fields"
    pieces "$tmp/code" "$tmp/labels"
    rows "$tmp/request" one '["$r/oracles",["$c/zundefined_Constraint","$c/z__UNKNOWN_Constraint",
        "$c/zConstrainUnpredictable"],"$n/0"]' r "$parent/paths/report.json" c "$tmp/code" \
        n "$tmp/constraints"
    observation choices "$tmp/constants" "$tmp/request" "$arm/text" "$arm/model.c"
    rows "$tmp/request" one '["$f",["$!each","$f",["$!with",["$!text","$/0"," ","$/1"],"$c/{}"]]]' \
        f "$fields" c "$tmp/code"
    observation getters "$tmp/getters" "$tmp/request" "$arm/src/v8_base.sail"
    rows "$tmp/gate.code" one '["$c/zCheckMOPSEnabled"]' c "$tmp/code"
    observation_gate "$tmp/gate.code" "$tmp/mops"
    : >"$tmp/rejected"
    proof_json "$work/plan.json" /controls >"$tmp/edits"
    total=$(proof_archive count "$tmp/edits")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        holds 'empty mutation' "[\"\$!all\",[\"\$!has\",\"\$c/0\",\"\$e/$edit/1\"],
            [\"\$!not\",[\"\$!equal\",\"\$e/$edit/1\",\"\$e/$edit/2\"]]]" c "$tmp/gate.code" e "$tmp/edits"
        rows "$tmp/gate.changed" one "[[\"\$!replace\",\"\$c/0\",\"\$e/$edit/1\",\"\$e/$edit/2\"]]" \
            c "$tmp/gate.code" e "$tmp/edits"
        reject "$(text "$tmp/edits" "/$edit/0")" observation_gate "$tmp/gate.changed" "$tmp/changed"
        edit=$((edit + 1))
    done
    contract "$tmp/oracles" "$tmp/mops"
    rows "$tmp/pairs" map "$tmp/constants" '"$"'
    rows "$tmp/request" one '["$r/oracles","$i/2","$e","$g","$c","$o"]' r "$parent/paths/report.json" \
        i "$tmp/inventory" e "$parent/paths/events.json" g "$tmp/getters" c "$tmp/pairs" o "$tmp/oracles"
    observation summary "$tmp/summary.rows" "$tmp/request"
    proof_json "$tmp/summary.rows" /0 >"$tmp/aliases"
    for name in aliases constants getters mops; do table "$name" "$tmp/$name"; done
    rows "$tmp/request" one '"$m/*/0"' m "$tmp/mops"
    proof_call "$tmp/numbered" write_traces terms "$tmp/request"
    proof_split "$tmp/numbered" "$tmp/keys" "$tmp/definitions"
    rows "$tmp/named" map "$tmp/aliases" '"$"'
    rows "$tmp/request" one '["$a","$c","$g",["$!each","$m",[["$!text","e",["$!position","$k","$/0"]],"$/1"]]]' \
        a "$tmp/named" c "$tmp/pairs" g "$tmp/getters" m "$tmp/mops" k "$tmp/keys"
    observation render "$data/ObservationRows.lean" "$tmp/request" "$tmp/definitions" \
        "$here/observations/ObservationRows.lean.in"
    from=paths
    for module in "$parent/paths"/*.lean; do
        name=${module##*/}
        [ "$name" = PathRows.lean ] || modules_of "${name%.lean}"
    done
    cp "$here/InnerObserve.lean" "$here/FeatureBank.lean" "$data/"
    proof_archive strings "$tmp/rejected" >"$tmp/lines"
    rows "$tmp/others" one '["$!counts","$s/2"]' s "$tmp/summary.rows"
    rows "$tmp/summary" one '{"paths":"$p/paths/report","wrappers":["$!size",["$!keys","$a"]],
        "indices":["$!size",["$!set",["$!each",["$!values","$a"],["$!text","$"]]]],
        "open_reads":"$s/1","other_helpers":["$!object","$o"],"mutations":["$!lines","$r/0"]}' \
        p "$stages" a "$tmp/aliases" s "$tmp/summary.rows" o "$tmp/others" r "$tmp/lines"
    proof_reader json_rows
    echo "$(proof_json "$tmp/summary" /indices) feature indices, $("$reader" counter "$tmp/others")"
    seal 1 '' <"$tmp/summary"
}

# requests_stage pairs the arguments of the helpers that the paths call.
requests_stage() {
    proof_pinned paths "$(option paths)" "$(pin paths)"
    proof_pinned observe "$(option observe)" "$(pin observe)"
    path_inputs
    rows "$work/helped" one '["$!each",["$!where",["$!each","$k",["$","$@",
        ["$!any",["$!in","helper","$e/{}/2/*/3/0"]]]],"$/2"],["$/0","$/1"]]' k "$corpus/keys.json" \
        e "$parent/paths/events.json"
    mkdir "$work/part"
    for part in keys:keys.json bodies:source.json codes:target.json fields:fields.json \
        observed:observed.json erased:erased generated:generated.json; do
        rows "$work/part/${part%:*}" one '["$!each","$h","$c/{/1}"]' h "$work/helped" \
            c "$corpus/${part#*:}"
    done
    lexical_contexts "$work/part" predicate
    aligned_events "$work/part"
    rows "$tmp/pairs" one '["$!pairs","$k","$p"]' k "$work/part/keys" p "$work/part/pairs"
    rows "$tmp/request" map "$corpus/keys.json" '["$","$e/{}/2",["$!each",["$!default","$p/{}",[]],
        [["$/0/0/0","$/0/0/1","$/0/2"],["$/1/0/0","$/1/0/1","$/1/2"]]]]' \
        e "$parent/paths/events.json" p "$tmp/pairs"
    proof_call "$tmp/selected" request_sites select "$tmp/request"
    rows "$tmp/contexts" one '["$!pairs","$k","$c"]' k "$work/part/keys" c "$work/part/contexts"
    rows "$tmp/records" map "$tmp/selected" '["$!chain","$c/{/0}",[["$/5","$/4","$/6","$/7"]]]' \
        c "$tmp/contexts"
    conditions arguments "$tmp/records" "$tmp/arguments" "$corpus/tags"
    rows "$tmp/calls" map "$tmp/selected" '["$!chain",["$!first","$",5],["$a/{@}"]]' a "$tmp/arguments"
    request_module "$tmp/rendered" "$tmp/calls"
    proof_split "$tmp/rendered" "$tmp/header" "$data/RequestRows.lean"
    from=observe
    for module in "$parent/observe"/*.lean; do
        name=${module##*/}
        modules_of "${name%.lean}"
    done
    local_modules local
    table requests "$tmp/calls"
    rows "$tmp/terms" one '["$!flatten","$c/*/5"]' c "$tmp/calls"
    contract "$tmp/oracles" "$tmp/terms"
    rows "$tmp/summary" one '["$!merge","$h",{"paths":"$p/paths/report","observe":"$p/observe/report",
        "oracles":"$o"}]' h "$tmp/header" p "$stages" o "$tmp/oracles"
    proof_json "$tmp/header" /counts >"$tmp/counts"
    proof_reader json_rows
    counted=$("$reader" counter "$tmp/counts")
    listed=$("$reader" python "$tmp/header")
    listed=$(printf '%s' "$listed" | sed "s/'counts': {[^}]*}/'counts': $counted/")
    listed=${listed#?}
    oracles=$("$reader" python "$tmp/oracles")
    echo "{'paths': '$(pin paths)', 'observe': '$(pin observe)', ${listed%?}, 'oracles': $oracles}"
    seal 1 '' <"$tmp/summary"
}
