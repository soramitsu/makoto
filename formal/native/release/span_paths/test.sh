#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/span_paths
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

# These hashes cover the original Python traces, controls, and Lean modules.
# The MKT checks consume actual words and Core, without using these hashes.
for kind in span text; do
    case "$kind" in
        span)
            rows=$here/rows.lean.inc
            expected=441dba96a07955872a29375581f0b547bb9863acd762f6bda71273fd81be4413
            container=bc98a00c331fa6e90605acb8e19229e49290abcf6fcf1ac26076bde2d5b04357
            ;;
        text)
            rows=$here/../text_writer_rows.lean.inc
            expected=c792e3fda9a9866e61f4c013b9c3e097ca4fb1f41b010604b39eec026d710840
            container=e8a2760bbc3bfb33f7ee96a4ce1e8c680345ff35dc2a5877e13688d9edd0a6af
            ;;
    esac
    jq -c --arg kind "$kind" --slurpfile edits "$here/edits.json" \
        --rawfile rows "$rows" --rawfile path "$here/path.lean.inc" \
        --rawfile length "$here/../../LengthWrite.lean.inc" \
        '.[$kind] + {tests:$edits[0][$kind],rows:$rows,path:$path,length:$length}' \
        "$here/image.json" > "$temp/$kind"
    "$bin" "audit-$kind" "$temp/$kind" > "$temp/observation"
    test "$(jq -cS . "$temp/observation" | digest)" = "$expected"
    if [ "$kind" = span ]; then
        jq '.code[117]=2333213313' "$temp/$kind" > "$temp/bad"
        reject audit-span "$temp/bad"
        grep -Fxq 'unexpected instruction at +0x1d4' "$temp/errors"
    fi
    "$bin" "bulk-$kind" "$temp/$kind" > "$temp/bulk-$kind"
    "$bin" "preflight-$kind" "$temp/$kind" > "$temp/preflight"
    "$bin" "tail-$kind" "$temp/$kind" > "$temp/tail"
    test "$(jq -cS . "$temp/bulk-$kind" "$temp/preflight" "$temp/tail" | digest)" = "$container"
    # The slot proof interleaves its own store observations between phases.
    jq -c '.code[0]+=1' "$temp/$kind" > "$temp/bad"
    reject "preflight-$kind" "$temp/bad"
    grep -Fxq 'unexpected instruction at +0x0' "$temp/errors"
    reject "bulk-$kind" "$temp/bad"
    "$bin" "tail-$kind" "$temp/bad" > "$temp/unchanged"
    cmp "$temp/unchanged" "$temp/tail"
    jq -c '.memcpy+=4' "$temp/$kind" > "$temp/bad"
    reject "tail-$kind" "$temp/bad"
    grep -Fxq 'wrong release bulk copy import' "$temp/errors"
    reject "bulk-$kind" "$temp/bad"
    "$bin" "preflight-$kind" "$temp/bad" > "$temp/unchanged"
    cmp "$temp/unchanged" "$temp/preflight"
    "$bin" "$kind" "$temp/$kind" > "$temp/result"
    cp "$temp/result" "$temp/$kind-result"
    if [ "$kind" = span ]; then
        jq -jr '.[2][0]' "$temp/result" > "$temp/SpanRows"
        test "$(digest < "$temp/SpanRows")" = e4d6046b44a24637963651104b6d7273abe25887bd2d2b2bbfc4a0a9063f39a9
        test "$(jq -jr '.[2][1]' "$temp/result" | digest)" = a2ff80c276f261254b79b67faeb3af12ba25029698d2e6e766011547f567ffce
    else
        jq -jr '.[2]' "$temp/result" > "$temp/TextRows"
        test "$(digest < "$temp/TextRows")" = 589edea03c34ff174d7d80f31d8b8125e414f6887dc9ed87b365f922da07da90
    fi
    for change in '.code[6]+=1' '.code[50]+=1' '.memcpy+=4' '.code|=.[0:32]' \
                  '.tests[0][1]=0' '.tests[0]=.tests[1]' 'del(.tests[0])' '.rows=""'; do
        jq -c "$change" "$temp/$kind" > "$temp/bad"
        reject "$kind" "$temp/bad"
    done
done
# A changed destination on the width increment still executes. The guard
# list must reflect its changed data flow, as the independent trace did.
jq -c '.code[43]+=1' "$temp/text" > "$temp/other"
"$bin" text "$temp/other" > "$temp/result"
test "$(jq -jr '.[2]' "$temp/result" | digest)" = 95aee901124f2c63c6f17ae698bdab625b6e061d34ef514a2d12100d0f907c37

jq -c '.callers' "$here/image.json" > "$temp/callers"
"$bin" callers "$temp/callers" > "$temp/wrappers"
test "$(jq -cS . "$temp/wrappers" | digest)" = 23db3017ccb7b4cb53baa22062288fa4d79e81fa69a4e9aeaff0c8af11047a5a
for change in '.target+=4' '.write_field.code[6]+=1024' '.write_bytes.code[7]-=4096' \
              '.write_field.code[11]+=1024' '.write_bytes.code[8]+=1'; do
    jq -c "$change" "$temp/callers" > "$temp/bad"
    reject callers "$temp/bad"
done
for name in write put_span write_bytes write_field; do
    case "$name" in
        write) expected=695a25cfe472b271fd8e010568a281fa229f371fb391e9b1c3b891acb835be8b ;;
        put_span) expected=192cfd8777246dd31160f849534cf7a56bd89cb026db94ffb1166ca224925f65 ;;
        write_bytes) expected=fd4a5f2dbf231f1f51b96c34c8533713a1039e467344d31b088e8c9e1cfc23d9 ;;
        write_field) expected=db45a21c75f849c43f8610df855bdb116ecb220b098eb23610c87847bb0e8dda ;;
    esac
    jq -c --arg name "$name" '.[]|select(.name==$name)' "$here/clauses.json" > "$temp/clause"
    "$bin" changed "$temp/clause" > "$temp/changed"
    test "$(digest < "$temp/changed")" = "$expected"
    jq -c --slurpfile bad "$temp/changed" '.ensures=$bad[0]' "$temp/clause" > "$temp/repeated"
    reject changed "$temp/repeated"
done
reject span "$temp/no-file"
reject callers "$temp/callers" extra
echo 'Matched 92 span and 104 Text instructions, 12 wrapper rows, 35 code edits and four signed edits'

# Flip the low bit at each position independently. The Python projection
# accepted 30 unvisited span words, 39 unvisited Text words and one ADD
# with a changed guard. It refused all 28 single-word wrapper edits.
for kind in span text; do
    jq -c --arg kind "$kind" --slurpfile base "$temp/$kind" '
        .[0] as $seen | $base[0] | range(.code|length) as $i |
        [($i == 43 and $kind == "text" or ($seen|index(4*$i)==null)),
         (.code[$i] |= if .%2==0 then .+1 else .-1 end)]' \
        "$temp/$kind-result" > "$temp/edits"
    while IFS= read -r edit; do
        printf '%s\n' "$edit" | jq -c '.[1]' > "$temp/other"
        case "$edit" in
            "[true,"*) "$bin" "audit-$kind" "$temp/other" > "$temp/trace" ;;
            *) reject "audit-$kind" "$temp/other" ;;
        esac
    done < "$temp/edits"
done
jq -c '("write_field","write_bytes") as $name | range(14) as $i |
       .[$name].code[$i] |= if .%2==0 then .+1 else .-1 end' "$temp/callers" > "$temp/edits"
while IFS= read -r edit; do
    printf '%s\n' "$edit" > "$temp/other"
    reject callers "$temp/other"
done < "$temp/edits"
echo 'Matched all 293 single-bit edit verdicts'

if [ "${SPAN_CHECK_LEAN:-0}" = 1 ]; then
    # The generated arithmetic obligations are independent of MakotoPkg.
    {
        echo 'import Lean'
        sed -n '/^set_option maxHeartbeats/,/^def wsub/p; /^theorem path0 /,/^def lanes /p' "$temp/SpanRows"
        sed -n '/^theorem text1 /,/^def positiveCopy /{ /^def positiveCopy /!p; }' "$temp/TextRows"
    } > "$temp/Prefix.lean"
    cd "$temp"
    lean -j1 -o Prefix.olean Prefix.lean
    echo 'Lean accepted 14 prefix paths and four copy lemmas'
    {
        echo 'import Lean'
        echo 'set_option maxRecDepth 16000'
        echo 'set_option maxHeartbeats 6000000'
        jq -r '.[1][]' bulk-span bulk-text
        cat "$here/container.lean.inc"
    } > Container.lean
    lean -j1 -o Container.olean Container.lean
    echo 'Lean accepted the container guards, capacity, encoding and separation lemmas'
fi
