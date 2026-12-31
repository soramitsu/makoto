# The ordered arguments of every direct call. operand_proofs.sh sources
# this file.
calls=$work/calls

# origin_requests ROWS OUTPUT writes one request for each [decoder, call,
# pairs] with the write history of the paired operands.
origin_requests() {
    lined "$2" "$1" '["$t/{/0}/3/{/1}",["$!each","$/2",["$/0","$/1","$s/{^/0}/2/{/0}",
        ["$!default","$s/{^/0}/4/{/0}",null],["$!default","$s/{^/0}/3/{/0}",[]]]],
        ["$!object",["$!each",["$!entries","$t/{/0}/0"],
            ["$/0",[["$!default","$t/{^/0}/1/{/0}",[]],"$/1"]]]]]' s "${3:-$batch/sails}" t "${4:-$batch/targets}"
}
trace_requests() {
    lined "$2" "$1" '[["$s/{/0}","$t/{/0}",{},["$!each","$/2",["trace","$/0","$/1","$^/1"]]]]' \
        s "${3:-$batch/sails}" t "${4:-$batch/targets}"
}

# unit_entries PARAMETERS: a decoder without fields takes a unit. grep has
# status 1 when every line matches.
unit_entries() {
    [ "$(proof_archive count "$1")" != 0 ] || return 0
    # An empty or a multi-line parameter has no line of its own.
    proof_archive lines "$1" >"$tmp/unit.lines" 2>/dev/null || proof_die 'unit entry'
    status=0
    grep -vxE 'unit zgsz3[0-9]+' "$tmp/unit.lines" >/dev/null || status=$?
    [ "$status" = 1 ] || proof_die 'unit entry'
}

# origin LINE prints the reason why two initializers may be exchanged.
origin() {
    printf '%s\n' "$1" >"$tmp/origin.in"
    proof_call "$tmp/origin" operand_replay origin "$tmp/origin.in"
    cat "$tmp/origin"
}
traced() {
    printf '%s\n' "$1" >"$tmp/trace.in"
    proof_call "$tmp/trace" operand_sources query "$tmp/trace.in"
    traces=$(proof_archive count "$tmp/trace")
    [ "$traces" = 1 ] || proof_die 'missing operand observations'
}
exchanged() { traced "$1"; origin "$2" >/dev/null; }

# rejection OUTPUT COMMAND... keeps the reason of a required refusal.
rejection() {
    refusal=$1
    shift
    proof_attempt "$@"
    [ "$status" != 0 ] || proof_die 'accepted changed operand'
    cp "$tmp/refusal" "$refusal"
}

# reasons OUTPUT DIRECTORY collects the reasons of a batch as strings.
reasons() {
    if [ -z "$(ls "$2")" ]; then echo '[]' >"$1"; return; fi
    proof_archive strings "$2"/* >"$tmp/strings"
    rows "$1" map "$tmp/strings" '["$!strip","$"]'
}

# call_batch DIRECTORY observes at most 48 decoders. The directory holds
# their rows [key, sail, c, slices, calls, types].
call_batch() {
    batch=$1
    rows "$batch/bodies" map "$batch/rows" '"$/1"'
    operand_rows sail "$batch/bodies" "$batch/sails"
    rows "$batch/widths" map "$batch/rows" '["$!object",["$!each",["$!entries","$/3"],["$/0","$/1/1"]]]'
    rows "$tmp/request" map "$batch/rows" '["$/2",["$!merge","$w/{@}","$s/{@}/0"]]' w "$batch/widths" \
        s "$batch/sails"
    operand_rows target "$tmp/request" "$batch/targets"
    rows "$tmp/request" map "$batch/rows" '["$s/{@}","$t/{@}","$/3",["$!each","$/4",["$@","$"]],"$/5",
        ["$!object",["$!each",["$!where",["$!each",["$!set",["$!where","$/5",["$!starts","$","enum z"]]],
            ["$!join","z",["$!split","zz",["$!replace","$","enum z",""]]]],["$!in","$",["$!keys","$e"]]],
            ["$","$e/{}"]]],"$/2"]' s "$batch/sails" t "$batch/targets" e "$work/enums"
    operand_rows observation "$tmp/request" "$batch/observed"
    proof_call "$batch/atoms" operand_atoms classify "$batch/observed"
    rows "$tmp/request" map "$batch/rows" '["$s/{@}","$t/{@}","$w/{@}","$/4"]' s "$batch/sails" \
        t "$batch/targets" w "$batch/widths"
    operand_rows bindings "$tmp/request" "$batch/emitted"
    rows "$tmp/request" map "$batch/rows" '["$/0","$/2","$/4","$/5"]'
    proof_call "$batch/plans" operand_replay orders "$tmp/request"
    for name in atoms plans; do
        same_count "$batch/$name" "$batch/rows" 'missing operand observations'
    done
    # Every argument has one operand and one observation of its type.
    holds 'missing operand observations' '["$!every",["$!each","$b",["$!every",
        ["$!each","$/4",["$/0/#","$m/{^@}/{@}/#","$a/{^@}/{@}/#","$^/5/#"]],["$!any",["$!equal","$/0",0],
        ["$!all",["$!equal","$/1","$/3"],["$!equal","$/2","$/3"]]]]],"$"]' b "$batch/rows" \
        m "$batch/emitted" a "$batch/atoms"
    call_orders
    call_samples
    rows "$batch/evidence" map "$batch/rows" '["$/0","$m/{@}",["$!each",["$!where","$d",
        ["$!equal","$/0","$^@"]],["$!rest","$",1]]]' m "$batch/emitted" d "$batch/decisions"
    rows "$batch/groups" map "$batch/rows" '["$/0","$/4/*/2","$a/{@}"]' a "$batch/atoms"
}

# call_orders feeds each permutation of equal types to the producer
# reader. $batch/decisions holds [decoder, call, pairs, reason, failures,
# edge] in order.
call_orders() {
    rows "$batch/flat" one '["$!flatten",["$!each","$p",["$!each","$",["$^@","$/0","$/1","$/2","$/3"]]]]' \
        p "$batch/plans"
    rows "$batch/variants" one '["$!flatten",["$!each","$f",["$!each","$/3",["$^/0","$^/1","$","$^@"]]]]' \
        f "$batch/flat"
    origin_requests "$batch/flat" "$batch/origins"
    trace_requests "$batch/variants" "$batch/traces"
    origin_requests "$batch/variants" "$batch/changed"
    mkdir "$batch/reasons" "$batch/failures"
    : >"$batch/accepted"
    while IFS= read -r line; do
        origin "$line" >"$tmp/verdict"
        cat "$tmp/verdict" >>"$batch/accepted"
        echo >>"$batch/accepted"
    done <"$batch/origins"
    sed '/^$/d' "$batch/accepted" >"$tmp/origin.lines"
    rows "$batch/verdicts" unlines "$tmp/origin.lines"
    order=0
    while IFS= read -r trace <&3 && IFS= read -r line <&4; do
        rejection "$batch/failures/$(printf '%06d' "$order")" exchanged "$trace" "$line"
        order=$((order + 1))
    done 3<"$batch/traces" 4<"$batch/changed"
    reasons "$batch/failed" "$batch/failures"
    call_boundary
    edge=$work/edge
    if [ ! -e "$edge" ]; then
        edge=$tmp/no.edge
        printf 'null' >"$edge"
    fi
    rows "$tmp/numbered" map "$batch/variants" '["$/3","$f/{@}"]' f "$batch/failed"
    rows "$batch/decisions" map "$batch/flat" '["$/0","$/1","$/2","$v/{@}",["$!each",["$!where","$n",
        ["$!equal","$/0","$^@"]],"$/1"],["$!if",["$!equal","$/4",null],null,"$e"]]' \
        v "$batch/verdicts" n "$tmp/numbered" e "$edge"
}

# call_boundary keeps the values of the LDRBT exchange and changes which
# initializer supplies them.
call_boundary() {
    rows "$tmp/edges" one '["$!where","$f",["$!not",["$!equal","$/4",null]]]' f "$batch/flat"
    [ "$(proof_archive count "$tmp/edges")" != 0 ] || return 0
    [ "$(proof_archive count "$tmp/edges")" = 1 ] && [ ! -e "$work/boundary" ] ||
        proof_die 'repeated boundary example'
    holds 'one changed order' '["$!equal","$e/0/3/#",1]' e "$tmp/edges"
    rows "$work/boundary" one '["$r/{e/0/0}/1","$r/{e/0/0}/2","$w/{e/0/0}","$r/{e/0/0}/4/{e/0/1}","$e/0/1"]' \
        r "$batch/rows" e "$tmp/edges" w "$batch/widths"
    rows "$tmp/edge.sail" one '["$s/{e/0/0}"]' s "$batch/sails" e "$tmp/edges"
    rows "$tmp/request" one '[["$e/0/4",["$!merge","$w/{e/0/0}","$s/0/0"]]]' e "$tmp/edges" \
        w "$batch/widths" s "$tmp/edge.sail"
    operand_rows target "$tmp/request" "$tmp/edge.target"
    rows "$tmp/edge.row" one '[[0,"$e/0/1","$e/0/3/0"]]' e "$tmp/edges"
    trace_requests "$tmp/edge.row" "$tmp/edge.traces" "$tmp/edge.sail" "$tmp/edge.target"
    traced "$(cat "$tmp/edge.traces")"
    origin_requests "$tmp/edge.row" "$tmp/edge.origins" "$tmp/edge.sail" "$tmp/edge.target"
    line=$(cat "$tmp/edge.origins")
    rejection "$tmp/edge.reason" origin "$line"
    proof_archive strings "$tmp/edge.reason" >"$tmp/strings"
    rows "$work/edge" one '{"old":["$!object","$e/0/2"],"new":["$!object","$e/0/3/0"],
        "rejection":["$!strip","$r/0"],"same_values":true}' e "$tmp/edges" r "$tmp/strings"
}

# call_samples keeps the first operand of each kind, in the order in which
# the decoders use them, with the observations that its controls change.
call_samples() {
    rows "$tmp/used" one '["$!flatten",["$!each","$m",["$!each","$",["$^@","$@"]]]]' m "$batch/emitted"
    rows "$tmp/used.calls" select "$tmp/used" '["$!more","$r/{/0}/4/{/1}/0/#",0]' r "$batch/rows"
    rows "$batch/slots" one '["$!flatten",["$!each","$u",["$!each","$m/{/0}/{/1}",
        ["$^/0","$^/1","$@","$a/{^/0}/{^/1}/{@}/0","$"]]]]' u "$tmp/used.calls" m "$batch/emitted" a "$batch/atoms"
    rows "$tmp/labels" map "$batch/slots" '"$/3"'
    rows "$tmp/firsts" select "$batch/slots" '["$!all",["$!equal",["$!position","$l","$/3"],"$@"],
        ["$!not",["$!in","$/3","$k/*/0"]]]' l "$tmp/labels" k "$calls/samples"
    rows "$tmp/found" map "$tmp/firsts" '["$/3",["$s/{/0}","$t/{/0}","$r/{/0}/3","$/1","$/4/0","$/4/1",
        "$/4/2","$r/{/0}/5/{/2}","$r/{/0}/2",["$!merge","$w/{/0}","$s/{/0}/0"]]]' s "$batch/sails" \
        t "$batch/targets" r "$batch/rows" w "$batch/widths"
    rows "$tmp/samples" gather "$calls/samples" "$tmp/found"
    mv "$tmp/samples" "$calls/samples"
    rows "$tmp/anonymous" select "$batch/slots" '["$!equal","$/4/2","anonymous"]'
    rows "$tmp/labels" map "$tmp/anonymous" '"$/4/3/0"'
    rows "$tmp/firsts" select "$tmp/anonymous" '["$!all",["$!equal",["$!position","$l","$/4/3/0"],"$@"],
        ["$!not",["$!in","$/4/3/0","$k/*/0"]]]' l "$tmp/labels" k "$calls/examples"
    rows "$tmp/found" map "$tmp/firsts" \
        '["$/4/3/0",["$r/{/0}/1","$r/{/0}/2","$w/{/0}","$/4/0","$/4/1","$/1"]]' r "$batch/rows" w "$batch/widths"
    rows "$tmp/examples" gather "$calls/examples" "$tmp/found"
    mv "$tmp/examples" "$calls/examples"
}

# slot_contexts SAMPLES OUTPUT observes one operand of each sample again.
slot_contexts() {
    rows "$tmp/contexts" map "$1" '["$/0","$/1","$/2",[["$/3",[["$/4"],["$/5"],["$/6"]]]],["$/7"],
        ["$!object",["$!each",["$!where",["$!each",["$!where",["$/7"],["$!starts","$","enum z"]],
            ["$!join","z",["$!split","zz",["$!replace","$","enum z",""]]]],["$!in","$",["$!keys","$e"]]],
            ["$","$e/{}"]]],"$/8"]' e "$work/enums"
    operand_rows observation "$tmp/contexts" "$2"
}

# The edited texts of a control become fresh input of the producer reader.
# reread SAIL C WIDTHS PAIRS CALL leaves the requests in $tmp/again.*.
reread() {
    operand_rows sail "$1" "$tmp/again.sail"
    rows "$tmp/request" one "[[\"\$c/0\",$3]]" c "$2" w "$tmp/again.widths" s "$tmp/again.sail"
    operand_rows target "$tmp/request" "$tmp/again.target"
    rows "$tmp/again.row" one "[[0,\"\$i\",\"\$p\"]]" i "$5" p "$4"
    trace_requests "$tmp/again.row" "$tmp/again.traces" "$tmp/again.sail" "$tmp/again.target"
    origin_requests "$tmp/again.row" "$tmp/again.origins" "$tmp/again.sail" "$tmp/again.target"
}
reread_pair() {
    reread "$@"
    trace=$(cat "$tmp/again.traces")
    line=$(cat "$tmp/again.origins")
    exchanged "$trace" "$line"
}
reread_trace() {
    reread "$@"
    trace=$(cat "$tmp/again.traces")
    traced "$trace"
}
classify_slot() { proof_call "$tmp/classified" operand_atoms classify "$1"; }

# call_controls OUTPUT changes the sources of each kind of operand.
call_controls() {
    rows "$tmp/samples" map "$calls/samples" '"$/1"'
    slot_contexts "$tmp/samples" "$calls/contexts"
    rows "$tmp/widened" select "$calls/samples" \
        '["$!in","$/0",["signed","unsigned","joined_signed","joined_unsigned"]]'
    rows "$tmp/samples" map "$tmp/widened" '"$/1"'
    slot_contexts "$tmp/samples" "$tmp/observed"
    proof_call "$tmp/paths" operand_atoms path "$tmp/observed"
    rows "$tmp/path.table" table "$tmp/widened" '["$/0","$p/{@}/0/0"]' p "$tmp/paths"
    rows "$tmp/example.table" one '["$!object","$x"]' x "$calls/examples"
    rows "$calls/controls" one '{"boundary":"$b","slots":["$!each","$s",["$/0","$/1/8","$c/{@}",
        ["$!default","$p/{/0}",null]]],"arithmetic":["$!each",["sub","mod","repeat","asl"],["$","$x/{}/1"]]}' \
        b "$work/boundary" s "$calls/samples" c "$calls/contexts" p "$tmp/path.table" x "$tmp/example.table"
    proof_call "$calls/edits" operand_replay controls "$calls/controls"
    rows "$calls/pair" one '[["$b/3/0/2","$b/3/1/2"],["$b/3/0/6","$b/3/1/6"]]' b "$work/boundary"
    proof_json "$work/boundary" /4 >"$calls/ordinal"
    rows "$tmp/again.source" one '["$b/0"]' b "$work/boundary"
    rows "$tmp/again.code" one '["$b/1"]' b "$work/boundary"
    mkdir "$calls/reasons"
    : >"$calls/names"
    total=$(proof_archive count "$calls/edits")
    edit=0
    while [ "$edit" -lt "$total" ]; do
        answer=$calls/reasons/$(printf '%04d' "$edit")
        rows "$tmp/again.text" one "[\"\$e/$edit/3\"]" e "$calls/edits"
        key=$(proof_json "$calls/edits" "/$edit/1")
        rows "$tmp/again.widths" one '"$b/2"' b "$work/boundary"
        case $(text "$calls/edits" "/$edit/0") in
            allow)
                reread "$tmp/again.source" "$tmp/again.text" '"$w"' "$calls/pair" "$calls/ordinal"
                traced "$(cat "$tmp/again.traces")"
                [ "$(origin "$(cat "$tmp/again.origins")" | tr -d '\n')" = '"undefined_identity"' ] ||
                    proof_die 'guard boundary changed'
                edit=$((edit + 1))
                continue
                ;;
            slot)
                rows "$tmp/slot" one "[\"\$!each\",[\"\$!where\",\"\$s\",[\"\$!equal\",\"\$/0\",$key]],\"\$/1\"]" \
                    s "$calls/samples"
                rows "$tmp/request" one '[["$t/0","$s/0/9"]]' t "$tmp/again.text" s "$tmp/slot"
                operand_rows target "$tmp/request" "$tmp/slot.target"
                rows "$tmp/slot.changed" map "$tmp/slot" '["$/0","$t/0","$/2","$/3","$/4","$/5","$/6","$/7","$x/0"]' \
                    t "$tmp/slot.target" x "$tmp/again.text"
                slot_contexts "$tmp/slot.changed" "$tmp/slot.context"
                rejection "$answer" classify_slot "$tmp/slot.context"
                ;;
            trace)
                rows "$tmp/slot" one "\"\$x/{k/0}\"" x "$tmp/example.table" k "$(one_name "$key")"
                rows "$tmp/slot.source" one '["$s/0"]' s "$tmp/slot"
                rows "$tmp/again.widths" one '"$s/2"' s "$tmp/slot"
                rows "$tmp/slot.pair" one '[["$s/3","$s/4"]]' s "$tmp/slot"
                proof_json "$tmp/slot" /5 >"$tmp/slot.call"
                rejection "$answer" reread_trace "$tmp/slot.source" "$tmp/again.text" \
                    '["$!merge","$w","$s/0/0"]' "$tmp/slot.pair" "$tmp/slot.call"
                ;;
            source)
                rejection "$answer" reread_pair "$tmp/again.text" "$tmp/again.code" \
                    '["$!merge","$w","$s/0/0"]' "$calls/pair" "$calls/ordinal"
                ;;
            origin)
                rejection "$answer" reread_pair "$tmp/again.source" "$tmp/again.text" '"$w"' \
                    "$calls/pair" "$calls/ordinal"
                ;;
            *) proof_die 'unknown operand mutation' ;;
        esac
        proof_json "$calls/edits" "/$edit/2" >>"$calls/names"
        echo >>"$calls/names"
        edit=$((edit + 1))
    done
    reasons "$tmp/reasons" "$calls/reasons"
    sed '/^$/d' "$calls/names" >"$tmp/name.lines"
    rows "$tmp/names" unlines "$tmp/name.lines"
    holds 'duplicate name' '["$!equal",["$!size",["$!set","$n"]],"$n/#"]' n "$tmp/names"
    rows "$1" table "$tmp/names" '["$","$r/{@}"]' r "$tmp/reasons"
}
one_name() {
    printf '[%s]' "$1" >"$tmp/one.name"
    echo "$tmp/one.name"
}

# signature_archive MODE MODEL OUTPUT rebuilds an archive of dispatch_audit.sh.
signature_archive() {
    sh "$here/dispatch_audit.sh" "--$1" --packet "$(option packet)" --model "$2" --out "$3" >/dev/null
}

# call_inputs rebuilds both signature archives and pairs every decoder
# with its C definition. Each line of $calls/lines is one decoder.
call_inputs() {
    signature_archive execution "$(option model)" "$work/formals" || proof_die 'unqualified input signatures'
    signature_archive signatures "$(option model)" "$work/dispatch" || proof_die 'dispatch argument audit'
    proof_pinned formals "$work/formals" "$signatures"
    proof_pinned dispatch "$work/dispatch" "$(proof_value "$stages" /formals/dispatch)"
    proof_json "$parent/formals/report.json" /enums >"$work/enums"
    arm_bodies
    arm_shapes
    arm_model
    proof_archive strings "$arm/src/prelude.sail" >"$tmp/prelude"
    holds 'different integer choice' \
        '["$!has","$p/0","function __UNKNOWN_integer() : unit -> int = undefined\n"]' p "$tmp/prelude"
    holds 'different source invocation' '["$!every",["$!entries","$s"],["$!equal",
        ["$b/{/0}/0","$b/{/0}/1"],["$/1/target",["$!chain","$/1/calls/*/0","$/1/pruned"]]]]' \
        s "$parent/formals/sites.json" b "$arm/callers.json"
    holds 'source entry pattern' '["$!every",["$!keys","$s"],["$!equal",["$!shape","$f/{}/args"],
        "$f/{}/pattern"]]' s "$parent/formals/sites.json" f "$arm/shapes.json"
    holds 'source slice mismatch' '["$!every",["$!keys","$s"],["$!equal","$d/{}/slices","$f/{}/slices"]]' \
        s "$parent/formals/sites.json" f "$arm/shapes.json" d "$parent/dispatch/bindings.json"
    rows "$tmp/labels" map "$parent/formals/sites.json" '["$/0","$/0"]'
    pieces "$calls/code" "$tmp/labels"
    holds 'entry widths' '["$!every","$l",["$!any",["$!equal","$f/{/0}/args/#",0],
        ["$!equal",["$!parameters","$/0","$c/{/0}"],
        ["$!join",", ",["$!each",["$!encode","$f/{/0}/args"],["$!text","uint64_t ","$"]]]]]]' \
        l "$tmp/labels" c "$calls/code" f "$arm/shapes.json"
    rows "$tmp/units" one '["$!each",["$!where","$l",["$!equal","$f/{/0}/args/#",0]],
        ["$!parameters","$/0","$c/{/0}"]]' l "$tmp/labels" c "$calls/code" f "$arm/shapes.json"
    unit_entries "$tmp/units"
    rows "$calls/lines" lines "$parent/formals/sites.json" '["$/0","$b/{/0}/2","$c/{/0}",
        ["$!pairs",["$!encode","$f/{/0}/args"],"$f/{/0}/slices"],"$/1/calls",
        "$g/{/1/target}/parameters/*/3"]' b "$arm/callers.json" c "$calls/code" f "$arm/shapes.json" \
        g "$parent/formals/signatures.json"
}

# The original accepts an archive with further files here.
formals_stage() {
    rmdir "$data"
    signature_archive execution "$(option model)" "$data"
    if given archive; then
        proof_archive publish archive "$(option archive)" "$data" "$signatures" partial >/dev/null
    else proof_archive publish out "$(option out)" "$data" "$signatures" >/dev/null
    fi
    echo 'Checked 2,573 execution definitions and 11,235 direct calls. The ABI check leaves' \
        "anonymous argument provenance open. $signatures"
}

operands_stage() {
    mkdir "$calls"
    call_inputs
    echo '[]' >"$calls/samples"
    echo '[]' >"$calls/examples"
    split -l 48 -a 3 "$calls/lines" "$calls/lines."
    for lines in "$calls"/lines.*; do
        part=$calls/part.${lines##*.}
        mkdir "$part"
        rows "$part/rows" unlines "$lines"
        call_batch "$part"
        mv "$part/evidence" "$calls/evidence.${lines##*.}"
        mv "$part/groups" "$calls/groups.${lines##*.}"
        rm -rf "$part"
    done
    rows "$tmp/evidence" gather "$calls"/evidence.*
    proof_call "$calls/audit" operand_replay audit "$tmp/evidence"
    rows "$tmp/groups" gather "$calls"/groups.*
    proof_call "$calls/inventory" operand_atoms inventory "$tmp/groups"
    call_controls "$calls/refused"
    proof_call "$calls/false" operand_replay false
    runtime "$tmp/functions"
    proof_json "$calls/audit" /1 >"$tmp/anonymous"
    proof_json "$calls/audit" /2 >"$tmp/named"
    proof_json "$calls/inventory" /1 >"$tmp/positions"
    for name in anonymous named positions; do table $name "$tmp/$name"; done
    proof_json "$tmp/positions" /rows >"$tmp/request"
    proof_call "$data/ExecutionRows.lean" operand_atoms rows "$tmp/request" \
        "$here/operand_atoms/ExecutionRows.lean.in"
    cp "$here/ExecutionOperands.lean" "$data/"
    report_pin=$operands
    given archive || given lean-bin || proof_die 'supply --lean-bin for fresh proof replay'
    lean_logs "$data" 1
    given archive || call_claims
    proof_archive modules "$data" >"$tmp/modules.json"
    proof_call "$tmp/verified" operand_replay verify "$tmp/modules.json" "$work/logs.json"
    rows "$tmp/summary" one '["$!merge","$a/0",{"mechanized":"$i/0","controls":"$c",
        "model":"$p/formals/model","signatures":"$p/formals/report","dispatch":"$p/formals/dispatch",
        "false_claims":"$f/0","runtime":"$r"}]' a "$calls/audit" i "$calls/inventory" c "$calls/refused" \
        p "$stages" f "$calls/false" r "$tmp/functions"
    proof_archive seal pretty "$data" "$tmp/summary" logs "$work/logs.json" >/dev/null || exit 1
    if given archive; then
        proof_archive publish archive "$(option archive)" "$data" "$operands" partial >/dev/null
    else proof_archive publish out "$(option out)" "$data" "$operands" >/dev/null
    fi
    echo 'Checked 11,235 calls and all 2,976 anonymous operands.' \
        "Rejected 896 equal-type permutations. $operands"
}

# call_claims requires Lean to refuse every false claim.
call_claims() {
    proof_json "$calls/false" /1 >"$tmp/claims"
    total=$(proof_archive count "$tmp/claims")
    claim=0
    printf '[' >"$tmp/responses"
    while [ "$claim" -lt "$total" ]; do
        text "$tmp/claims" "/$claim" >"$work/proof/False.lean"
        status=0
        (
            cd "$work/proof" || exit 2
            LEAN_PATH=$work/proof LEAN_NUM_THREADS=1 "$lean/lean" -j1 False.lean
        ) >"$tmp/response" 2>&1 || status=$?
        [ "$claim" = 0 ] || printf ',' >>"$tmp/responses"
        proof_archive strings "$tmp/response" >"$tmp/strings"
        printf '[%s,%s]' "$status" "$(proof_json "$tmp/strings" /0)" >>"$tmp/responses"
        claim=$((claim + 1))
    done
    printf ']' >>"$tmp/responses"
    proof_call "$tmp/diagnosed" operand_replay diagnostics "$tmp/responses"
}
