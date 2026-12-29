#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/prefix_writers
else
    bin=$1
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo "Unexpected acceptance of $1" >&2
        exit 1
    fi
    grep -Fxq 'invalid linked prefix writer' "$temp/error"
}

"$bin" writers "$here/entries.json" > "$temp/paths"
test "$(digest "$temp/paths")" = 2ddd6d8db1392a8ce5ed481da01564dc98d5373992dbb7eb858a2cb3fd6a8a24
jq -e '(.[1]|length)==78 and (.[0]|length)==7' "$temp/paths" > /dev/null
for change in 'del(.[0])' '.[1]=.[2]' '.[0][1]|=.[0:8]'; do
    jq -c "$change" "$here/entries.json" > "$temp/bad"
    reject writers "$temp/bad"
done
jq -c '.[]|select(.[0]=="payload::put_prefix")|.[1]' "$here/entries.json" > "$temp/prefix"
"$bin" control "$temp/prefix" > "$temp/reached"
for edit in '20 65536' '49 1024'; do
    set -- $edit
    jq -c --argjson i "$1" --argjson n "$2" \
      '.[$i]|=if ((./$n|floor)%2)==0 then .+$n else .-$n end' "$temp/prefix" > "$temp/bad"
    reject control "$temp/bad"
done

# Every plus denotes a low-bit edit accepted by the original lift.
# All accepted edits must emit the original instruction count and lemmas.
jq -c '.[]|[.]' "$here/entries.json" > "$temp/leaves"
index=0
while read -r mask; do
    index=$((index+1))
    sed -n "${index}p" "$temp/leaves" > "$temp/leaf"
    "$bin" leaf "$temp/leaf" > "$temp/ref"
    jq -cr --arg mask "$mask" '
        if (.[0][1]|length)!=($mask|length) then error("bad mask") else . end |
        range(.[0][1]|length) as $i | [$mask[$i:$i+1],
        ((.[0][1][$i]|=if .%2==0 then .+1 else .-1 end)|tojson)] | @tsv' "$temp/leaf" > "$temp/edits"
    while read -r verdict row; do
        printf '%s\n' "$row" > "$temp/bad"
        if [ "$verdict" = + ]; then
            "$bin" leaf "$temp/bad" > "$temp/out"
            cmp "$temp/ref" "$temp/out"
        else
            reject leaf "$temp/bad"
        fi
    done < "$temp/edits"
done <<'MASKS'
--------------------------------+++-------------------++++-----+-------
---------------------------------+++-----------++++-----+-------
----------------------------------+++-----------++++-----+-------
----------------------------+++-----------++++--------
-----------------------------+++-----------++++--------
------------------------------+++-----------++++--------
------------------------------+++-----------++++--------
MASKS
echo 'Matched seven writer lifts, 78 distinct lemmas and all 421 single-bit edits'

for mode in span text; do
    jq -c --arg mode "$mode" '.[$mode].code' "$here/../span_paths/image.json" > "$temp/code"
    "$bin" "$mode" "$temp/code" > "$temp/ref"
    case "$mode" in
        span) expected=723fede9a9b84f26fb858160b7b1ce64d9802f360d6a9676cb28d6269d936c8c ;;
        text) expected=2a5a47f84030344f0d151ca63967cfa0ff723e1ad9614b47d29681df95edfd46 ;;
    esac
    test "$(digest "$temp/ref")" = "$expected"
    jq -r --slurpfile data "$temp/ref" '
        range(length) as $i | [$i,($data[0][0]|index(4*$i)!=null),
        ((.[$i]|=if .%2==0 then .+1 else .-1 end)|tojson)] | @tsv' "$temp/code" > "$temp/edits"
    while read -r i seen row; do
        printf '%s\n' "$row" > "$temp/bad"
        case "$mode-$i" in
            text-36) hash=d19aad9b682007d3673fc22a82e87ba9655e02262f3518812b8889826e42b4d2 ;;
            text-43) hash=5bac2399d40de9269dafaf849cf1e7d82772bb7048cb5051724b6330506f7cde ;;
            *)
                if [ "$seen" = true ]; then reject "$mode" "$temp/bad"; continue; fi
                hash=$expected
                ;;
        esac
        "$bin" "$mode" "$temp/bad" > "$temp/out"
        test "$(digest "$temp/out")" = "$hash"
    done < "$temp/edits"
done
echo 'Matched 14 embedded paths and all 265 single-bit edits'

if [ "${WRITER_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    {
        echo 'import Lean'
        echo 'set_option maxRecDepth 16000'
        echo 'set_option maxHeartbeats 6000000'
        jq -r '.[1][]' paths
    } > PrefixWriters.lean
    lean -j1 -DwarningAsError=true -o PrefixWriters.olean PrefixWriters.lean
    echo 'Lean accepted all 78 path obligations'
fi
