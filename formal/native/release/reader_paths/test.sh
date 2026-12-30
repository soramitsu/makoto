#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/reader_paths
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

jq -c --rawfile template "$here/../span_reader_result.lean.inc" \
    --slurpfile edits "$here/edits.json" --rawfile alternate "$here/fixtures/span.lean.inc" \
    --rawfile control "$here/span_control.lean.inc" \
    '.+{template:$template,edits:$edits[0],alternate:$alternate,control:$control}' \
    "$here/image.json" > "$temp/spans"
jq -c --rawfile template "$here/../length_readers.lean.inc" \
    --rawfile difference "$here/difference.lean.inc" --rawfile source "$here/source.lean.inc" \
    --rawfile length "$here/fixtures/length.lean.inc" --rawfile count "$here/fixtures/count.lean.inc" \
    '.+{template:$template,difference:$difference,source:$source,length:$length,count:$count}' \
    "$here/image.json" > "$temp/lengths"

# The hashes refer to the original emitted Lean and canonical mutation reports.
"$bin" spans "$temp/spans" > "$temp/span-result"
jq -jr '.[0]' "$temp/span-result" > "$temp/SpanRead"
test "$(digest < "$temp/SpanRead")" = 5798712c75face1f5b9c1f72c2255250127f5a54b37eb4c85fccc502c3742d8e
test "$(jq -jr '.[1]' "$temp/span-result" | digest)" = b7a63d3805f6fd6a47016c59bc4013e365bf537053b437fc718ce1fe568442eb
test "$(jq -cj '.[2]' "$temp/span-result" | digest)" = 4fb44e7375e4bc072119cdfcfb50f2dde88fba8c1dd039bb97ec4327f3ca1bbb
"$bin" lengths "$temp/lengths" > "$temp/length-result"
jq -jr '.[0]' "$temp/length-result" > "$temp/LengthReaders"
test "$(digest < "$temp/LengthReaders")" = b592a9056c81e49f98f80b578dfc43d9e3fae66c226f3874c44702b89c2d0e11
test "$(jq -jr '.[1]' "$temp/length-result" | digest)" = 13f3beb500f85c319a413aee940ebe98f066da459f1f4c094acc25dc6c392e2a
test "$(jq -Scj '.[2]' "$temp/length-result" | digest)" = 05b9a28f7f35dc0cc790a19d3c28a07b86e5ed497ad447a9c6654a8d398d2069

for name in get_span read_field read_bytes read_length read_count; do
    case "$name" in
        get_span) expected=960d02dafa172b0c3c137aaed77410b77b02cb4eb40479f06579b2ce19a7d244 ;;
        read_field) expected=54928104650a01f93ca9e3dd1760d30290ebbc8d7f2b560397e0205a92bf2f19 ;;
        read_bytes) expected=0926f668b6bbf1e9991cd32bcadb1c29e0a53f9ba7a1c00a9f13ff5cbacc1cf1 ;;
        read_length) expected=df7a08f2186cb46c249423772867f9ac0dcdc5066ac34928a8f7edc29df46258 ;;
        read_count) expected=c80fb11ce6719e8fc996ac40db984feced430c8fc1bbace614327273f13c616c ;;
    esac
    jq -cSj --arg name "$name" '.[$name]' "$here/clauses.json" > "$temp/clause"
    case "$name" in
        read_length|read_count)
            "$bin" layout "$temp/clause" > "$temp/changed"
            "$bin" layout "$temp/changed" > "$temp/restored"
            cmp "$temp/clause" "$temp/restored"
            jq -c '.+.' "$temp/clause" > "$temp/bad"
            reject layout "$temp/bad"
            ;;
        *)
            "$bin" polarity "$temp/clause" > "$temp/changed"
            reject polarity "$temp/changed"
            ;;
    esac
    test "$(digest < "$temp/changed")" = "$expected"
done
for edit in '.target+=4' '.alternate=""' '.get_span.pc+=1' '.edits.public[0]=.edits.public[1]' \
            '.template=""' '.edits.private[0][1]=0' '.read_field.code+= [0]'; do
    jq -c "$edit" "$temp/spans" > "$temp/bad"
    reject spans "$temp/bad"
done
for edit in '.target+=4' '.count=""' '.template=""' '.read_count.code+=[0]'; do
    jq -c "$edit" "$temp/lengths" > "$temp/bad"
    reject lengths "$temp/bad"
done
reject layout "$temp/no-file"
reject spans "$temp/spans" extra
echo 'Matched 108 span cases, two length modes, 24 machine edits and five source edits'
# Repack the retained words into a small image. Its file offsets differ
# from the linked addresses so confusing the two fails the comparison.
jq -nc '{"payload::get_prefix":0,"payload::get_span":1,"payload::read_field":2,
         "payload::read_bytes":3,"payload::read_length":4,"payload::read_count":5}' > "$temp/ids"
jq -c '. as $img |
    reduce ("get_span","read_field","read_bytes","read_length","read_count") as $name
    ({at:4,rows:[[0,$img.target,0,4]]};
     (($img[$name].code|length)*4) as $n |
     .rows += [[(.rows|length),$img[$name].pc,.at,$n]] | .at += $n) | .rows' \
    "$here/image.json" > "$temp/ranges"
jq -r '0,.get_span.code[],.read_field.code[],.read_bytes.code[],.read_length.code[],.read_count.code[]' \
    "$here/image.json" | awk '{ n=$1; for(i=0;i<4;i++){printf "%02x",n%256; n=int(n/256)} }' | \
    xxd -r -p > "$temp/image"
for kind in span length; do
    jq -c 'del(.get_span,.read_field,.read_bytes,.read_length,.read_count,.target)' \
        "$temp/${kind}s" > "$temp/sources"
    "$bin" "linked-${kind}s" "$temp/ids" "$temp/ranges" "$temp/image" "$temp/sources" > "$temp/bound"
    jq -e --slurpfile result "$temp/$kind-result" --slurpfile img "$here/image.json" '
        .[0]==$result[0] and (.[1]|length)==(if .[1].read_count then 2 else 3 end) and
        (.[1] | to_entries | all(.key as $n | .value.start==$img[0][$n].pc and
            .value.words==($img[0][$n].code|length) and (.value.machine_sha256|length)==64 and
            (if .value.target then .value.target==$img[0].target else true end)))' "$temp/bound" >/dev/null
    for edit in '.[0][1]+=4' '.+.' '.[0][3]=0'; do
        jq -c "$edit" "$temp/ranges" > "$temp/bad"
        reject "linked-${kind}s" "$temp/ids" "$temp/bad" "$temp/image" "$temp/sources"
    done
done

jq -c '. as $clauses | {fns:[("get_prefix","get_span","read_field","read_bytes","read_length","read_count")
        as $n | {name:{module:"payload",name:$n},ensures:$clauses[$n]}]}' "$here/clauses.json" > "$temp/core"
for kind in spans length count; do
    case "$kind" in
        spans) indices="1 2 3"; mode=polarity ;;
        length) indices=4; mode=layout ;;
        count) indices=5; mode=layout ;;
    esac
    cp "$temp/core" "$temp/expected"
    for i in $indices; do
        jq -c ".fns[$i].ensures" "$temp/core" > "$temp/clause"
        "$bin" "$mode" "$temp/clause" > "$temp/changed"
        jq -c --slurpfile x "$temp/changed" ".fns[$i].ensures=\$x[0]" "$temp/expected" > "$temp/next"
        mv "$temp/next" "$temp/expected"
    done
    "$bin" "change-$kind" "$temp/core" "$temp/ids" > "$temp/actual"
    jq -e --slurpfile x "$temp/expected" '.==$x[0]' "$temp/actual" >/dev/null
    jq -c '.fns[].name.module="other"' "$temp/core" > "$temp/bad"
    reject "change-$kind" "$temp/bad" "$temp/ids"
done
jq -nc --arg hash "$(digest < "$temp/image")" '
    {image_sha256:$hash,prefix_control_flow:{reachable_words:2,unreachable_word_offsets:[8]},
     entries:{get_prefix:{function_words:3}}}' > "$temp/prefix"
test "$("$bin" prefix "$temp/prefix" "$temp/image")" = true
for edit in '.prefix_control_flow.reachable_words+=1' '.image_sha256=""' '.entries.get_prefix.function_words=1'; do
    jq -c "$edit" "$temp/prefix" > "$temp/bad"
    reject prefix "$temp/bad" "$temp/image"
done
echo 'Matched linked image projections, prefix coverage and the three changed Core programs'


# The original symbolic executor accepted one redundant MOV change
# at get_span+0x54. The retained W8 is the zero tag. X9 is cleared next.
jq -c '("get_span","read_field","read_bytes") as $n | range(.[$n].code|length) as $i |
    [($n=="get_span" and $i==21), (.[$n].code[$i] |= if .%2==0 then .+1 else .-1 end)]' \
    "$temp/spans" > "$temp/edits"
while IFS= read -r edit; do
    printf '%s\n' "$edit" | jq -c '.[1]' > "$temp/other"
    case "$edit" in
        "[true,"*) "$bin" spans "$temp/other" > "$temp/actual"
                   cmp "$temp/span-result" "$temp/actual" ;;
        *) reject spans "$temp/other" ;;
    esac
done < "$temp/edits"

# Of all single-bit changes, only CMP's 12 immediate bits and CSET's
# EQ/NE selector produce another supported wrapper in each routine.
jq -c '("read_length","read_count") as $n | range(3) as $i | range(32) as $b |
    pow(2;$b) as $m |
    [(($i==0 and $b>=10 and $b<22) or ($i==1 and $b==12)),
     (.[$n].code[$i] |= if (./$m|floor)%2==0 then .+$m else .-$m end)]' \
    "$temp/lengths" > "$temp/edits"
while IFS= read -r edit; do
    printf '%s\n' "$edit" | jq -c '.[1]' > "$temp/other"
    case "$edit" in
        "[true,"*) "$bin" lengths "$temp/other" > "$temp/actual"
                   jq -jr '.[0]' "$temp/actual" > "$temp/changed"
                   if cmp -s "$temp/LengthReaders" "$temp/changed"; then exit 1; fi ;;
        *) reject lengths "$temp/other" ;;
    esac
done < "$temp/edits"
echo 'Matched 101 span and 192 length/count single-bit verdicts'

if [ "${READER_CHECK_LEAN:-0}" = 1 ]; then
    {
        echo 'import Lean'
        echo 'set_option maxRecDepth 16000'
        sed -n '/^def rows :/,/^def getSpan /{ /^def getSpan /!p; }' "$temp/SpanRead"
        sed -n '/^def lengthMode /p; /^def countMode /p' "$temp/LengthReaders"
        echo 'example : ∀ l : Fin 3, lengthMode l = mode 1 l false ∧ countMode l = mode 2 l false := by decide'
    } > "$temp/Readers.lean"
    cd "$temp"
    lean -j1 -o Readers.olean Readers.lean
    echo 'Lean checked mode selection, physical rows and both forwarding modes'
fi
