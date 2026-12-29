#!/usr/bin/env bash
# Measure the C implementation, then validate every prefix with Makoto.
set -euo pipefail
usage() {
    echo "Usage: $0 --history DIR [--sanitize] [--modules NEW_DIR]"
}
history=
sanitize=false
modules=
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; history=$2; shift ;;
        --sanitize) sanitize=true ;;
        --modules) [[ $# -ge 2 ]] || { usage >&2; exit 2; }; modules=$2; shift ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
[[ -n $history ]] || { usage >&2; exit 2; }
history=$(cd "$history" && pwd -P)
if [[ -n $modules ]]; then
    mkdir "$modules"
    modules=$(cd "$modules" && pwd -P)
fi
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/payload-trace.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    local package=$1
    mkdir "$work/$package"
    cp -R "$here/$package/Kamotsu.toml" "$here/$package/src" "$work/$package/"
    "${KAMOTSU:-kamotsu}" --package "$work/$package" build >&2
    echo "$work/$package/target/debug/$package"
}
reader=${TABLE_READER:-$(build table_reader)}
table=${TABLE_REPLAY:-$(build table_replay)}
trace=${PAYLOAD_TRACE:-$(build payload_trace)}

cp "$here"/{payload_observe,payload_capacity,table_cases}.c "$work/"
cp "$history/process.c" "$work/original.c"
cp "$history/table_cases.json" "$work/cases.json"
cd "$work"
"$table" inputs cases.json > commands
sed '1d' commands > steps
# All three changes require the reviewed C digest and unique drop sites.
for order in keys entries buckets; do "$trace" "$order" original.c > "$order.c"; done
flags=(-std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS)
description="ordinary C"
if "$sanitize"; then
    flags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
    description="ASan and UBSan"
fi
compile() {
    cp "$1" process.c
    cc "${flags[@]}" table_cases.c -o observe
}
prefix() {
    local n=$1
    { echo "$n"; if (( n > 0 )); then head -n "$n" steps; fi; } | ./observe > replies 2> records
    jq -c --argjson n "$n" '.[:$n]' cases.json > prefix.json
    { printf '['; paste -sd, - < replies; printf ']'; } > actual.json
    "$table" compare prefix.json actual.json >/dev/null
    if (( n != 0 )); then printf ','; fi
    printf '['
    paste -sd, - < records
    printf ']'
}
compile original.c
{
    printf '['
    for ((n=0; n<=35; n++)); do prefix "$n"; done
    compile keys.c
    prefix 7
    compile entries.c
    prefix 15
    compile buckets.c
    prefix 35
    printf ']\n'
} > traces
"$trace" capture cases.json traces > owners

capacity() {
    local program=$1 status=$2 message=$3 result=0
    cp "$program" process.c
    cc "${flags[@]}" payload_capacity.c -o observe
    ./observe > out 2> err || result=$?
    test "$result" = "$status"
    test ! -s out
    if [[ -n $message ]]; then printf '%s\n' "$message" | cmp - err; else test ! -s err; fi
}
capacity original.c 0 ""
for edit in skipKey skipEmpty sentinel wrongSize; do
    "$reader" variant original.c "$here/table_reader/PayloadC.c.in" \
        "$here/table_reader/PayloadC.json" "$edit" > variant.c
    case $edit in
        skipKey|skipEmpty) reason='missing payload release' ;;
        sentinel) reason='unexpected payload release' ;;
        wrongSize) reason='wrong payload request' ;;
    esac
    capacity variant.c 1 "$reason"
done
message="Matched 35 calls and 36 prefix cleanups with $description. Rejected 12 changed lifetime records, detected 3 reordered C drops and caught four changed capacity or key drops."
if [[ -n $modules ]]; then
    echo "$message" >&2
    cp cases.json table_cases.json
    cp owners payload_owners.json
    "$trace" check table_cases.json payload_owners.json >/dev/null
    "$reader" render original.c "$here/table_reader/PayloadC.c.in" \
        "$here/table_reader/PayloadC.json" "$here/PayloadC.lean.inc" > PayloadC.evidence
    bash "$here/transport.sh" --payload > generated
    printf '%s\n' PayloadFixture PayloadReplay PayloadLedger | cmp - generated
    cp owners "$modules/payload_owners.json"
    while read -r name; do
        case $name in
            PayloadC|PayloadFixture|PayloadReplay|PayloadLedger) file=$name.evidence ;;
            *) file=$here/$name.lean.inc ;;
        esac
        cp "$file" "$modules/$name.lean"
    done < "$here/payload_trace/modules"
    cat "$here/payload_trace/modules"
else
    cmp owners "$history/payload_owners.json"
    echo "$message"
fi
