#!/bin/sh
# Compare templates with results recorded from the Python expressions that
# they replace in the operand driver. Usage: test.sh [EXECUTABLE]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ $# -gt 0 ]; then checker=$1
else
    "${KAMOTSU:-kamotsu}" --package "$here" build >&2
    checker=$here/target/debug/json_rows
fi
cases=$here/cases
for name in code sail calls tags; do jq ".$name" "$cases/docs.json" >"$work/$name"; done

templates=0
tab=$(printf '\t')
while IFS="$tab" read -r mode template expected; do
    set -- "${mode%% *}"
    [ "$mode" = one ] || set -- "$@" "$work/${mode#* }"
    if [ "$1" = slice ]; then set -- "$@" "${template% *}" "${template#* }"
    else
        set -- "$@" "$template"
        for name in code sail calls tags; do set -- "$@" "$name" "$work/$name"; done
    fi
    "$checker" "$@" >"$work/actual"
    printf '%s\n' "$expected" >"$work/expected"
    if ! cmp "$work/expected" "$work/actual"; then echo "different result for $template" >&2; exit 1; fi
    templates=$((templates + 1))
done <"$cases/templates"

"$checker" lines "$work/calls" '["$!rest","$",1]' >"$work/lines"
cmp "$cases/lines" "$work/lines"
"$checker" unlines "$work/lines" "$work/lines" >"$work/whole"
"$checker" map "$work/calls" '["$!rest","$",1]' >"$work/half"
"$checker" gather "$work/half" "$work/half" | cmp - "$work/whole"
{ "$checker" python "$cases/shown.json"; "$checker" counter "$cases/counts.json"; } | cmp "$cases/shown.txt" -
echo '[["f","zf"],["R","zR"]]' >"$work/labels"
"$checker" cut "$cases/model.c" "$cases/spans.json" "$work/labels" | cmp "$cases/cut.json" -
# The text between a declaration and its definition holds the scratch state.
printf 'x\nunit zf(unit);\nlbits zghz31;\nunit zf(unit u)\n{\n}' >"$work/scratch"
echo '{"zf":[31,50],"x":[0,1]}' >"$work/spans"
echo '[["f","zf","unit"]]' >"$work/labels"
[ "$("$checker" cut "$work/scratch" "$work/spans" "$work/labels")" = '{"f":"lbits zghz31;\n"}' ]
cat >"$work/plan" <<'EOF'
{"layouts":["struct zTuple"],"externs":[["uint64_t zR;","uint64_t zR;"]]}
EOF
{ sed -n '/^struct/,/^}/p' "$cases/model.c"; echo 'extern uint64_t zR;'; } >"$work/expected"
"$checker" interface "$cases/model.c" "$work/plan" | cmp "$work/expected" -

refusals=0
refuse() {
    if "$checker" "$@" >"$work/output" 2>"$work/error"; then echo "accepted $*" >&2; exit 1; fi
    [ ! -s "$work/output" ]
    refusals=$((refusals + 1))
}
refuse one '"$tags/other"' tags "$work/tags"
refuse one '"$other/a"' tags "$work/tags"
refuse one '["$!unknown",1]'
refuse one '["$!replace","a","b","c"]'
refuse one '["$!replace-all","a","b","c"]'
refuse one '["$!pairs",["a","a"],[1,2]]'
refuse one '["$!pairs",["a"],[1,2]]'
refuse one '["$!minus",1,2]'
refuse one '["$!sort",[1,"a"]]'
refuse one '["$!not",1]'
refuse one '["$!where",[1],1]'
refuse one '["$!position",["a"],"b"]'
refuse one '["$!parameters","zdecode_b","$c/zdecode_a"]' c "$work/code"
refuse one '{"a":1'
refuse map "$work/calls" '"$/9"'
refuse table "$work/calls" '["$/0",1]'
refuse select "$work/calls" '"$/0"'
echo '[["f","zg"]]' >"$work/labels"
refuse cut "$cases/model.c" "$cases/spans.json" "$work/labels"
echo '[["f","zf","bool"]]' >"$work/labels"
refuse cut "$work/scratch" "$work/spans" "$work/labels"
echo '{"layouts":["struct zOther"],"externs":[]}' >"$work/plan"
refuse interface "$cases/model.c" "$work/plan"
echo '{"layouts":[],"externs":[["bool zR;","bool zR;"]]}' >"$work/plan"
refuse interface "$cases/model.c" "$work/plan"
refuse unknown "$work/calls"
echo "Checked $templates templates, 9 documents and $refusals refusals."
finished=yes
