#!/bin/sh
# Regression fixtures for the execution signature and direct call readers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/execution_abi
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
# The reader also answers 1 without a reason for a file that is missing.
reject() { # MODE FILE...
    for input do
        [ "$input" = "$1" ] || [ -s "$input" ] || { echo "missing input $input" >&2; exit 1; }
    done
    if "$bin" "$@" >out 2>err; then
        echo "accepted edited $1 inputs" >&2
        exit 1
    else
        status=$?
        [ "$status" = 1 ] && [ ! -s out ] || exit 1
    fi
}

cases=$here/cases.json
gold=$here/verdicts.json

# Small inputs exercise the same parsers. The production source entry also
# requires the complete inventory of declarations and decoder calls.
cat >demo <<'JSON'
[["demo.sail","val execute_demo : bits(8) -> unit\nfunction execute_demo (x) = {\n    ()\n}\nfunction decode_demo (x) = {\n    execute_demo(x)\n}\n"]]
JSON
"$bin" sample demo >out
jq -e '.[0].zexecute_demo[2]=="bits(8) -> unit" and .[1].zdecode_demo[1]==[["x"]]
       and .[2].zdecode_demo==["demo.sail",6]' out >/dev/null
reject source demo
for edit in 's/    execute_demo(x)/    execute_other(x)/' 's/val execute_demo/val execute_other/'; do
    sed "$edit" demo >bad
    reject sample bad
done
jq -c '.signature|map(.)' "$cases" >args
"$bin" signature args >out
jq -cS . out >sorted
[ "$(shasum -a 256 sorted|cut -d' ' -f1)" = 7b4918eb258047ecf4d446e3275557f10b51360a2c7e57b3ef3ce8ad8de885b2 ]
jq -c '.header|map(.)' "$cases" >args
"$bin" header args >out
jq -e '.==[null,null,null,null,null,null,null,null,"zgsz3208786"]' out >/dev/null
jq -c '.site|map(.[0])' "$cases" >args
"$bin" site args >out
jq -ec '.site|map(.[1])' "$cases" >expected
jq -c . out | cmp expected -
jq -c '[.scope]' "$cases" >args
"$bin" scope args >out
jq -e '.==[[["zexecute_demo",["zx","zx"],["uint64_t","uint64_t"]]]]' out >/dev/null
jq -c '[.insert]' "$cases" >args
"$bin" pair args >out
jq -c '[.insert[2][:8]]' "$cases" >expected
jq -c . out | cmp expected -

printf '%s\n' 'enum SRType = {SRType_LSL, SRType_ROR}' >sail
jq -c '[.enum[0]]' "$cases" >types
jq -r '.enum[2]' "$cases" >inventory
"$bin" enums types sail inventory >out
jq -e '.=={"SRType":["SRType_LSL","SRType_ROR"]}' out >/dev/null
jq -c '.dimension[1:3]' "$cases" >factors
"$bin" fragment factors "$here/Dimension.c.in" >expected
jq -j '.dimension[0]' "$cases" | cmp expected -
jq -c '[.dimension | [.[0],.[3],.[4],"zgaz34"]]' "$cases" >args
"$bin" dimension args >out

# Every negative case is replayed through its corresponding positive entry.
# The four token edits are compared directly here. The packet replay also
# passes them to the independent reader of renamed C temporaries.
"$bin" controls "$cases" >tests
jq -e --slurpfile g "$gold" '
  .[1]==$g[0].boundary and (.[0]|length)==42 and
  (.[0]|map(.[0])|sort)==($g[0].controls|keys)' tests >/dev/null
n=0
while [ "$n" -lt 42 ]; do
    jq -c ".[0][$n]" tests >trial
    label=$(jq -r '.[0]' trial)
    mode=$(jq -r '.[1]' trial)
    case $mode in
        dimension)
            jq -j '.[2][0]' trial >raw
            if ! cmp -s raw expected; then
                case $label in
                    'changed dimension '*) n=$((n+1)); continue ;;
                    *) exit 1 ;;
                esac
            fi
            jq -c '[.[2] | [.[0],.[3],.[4],"zgaz34"]]' trial >args
            reject dimension args
            ;;
        enum)
            jq -r '.[2][1]' trial >altered
            reject enums types sail altered
            ;;
        *)
            jq -c '[.[2]]' trial >args
            reject "$mode" args
            ;;
    esac
    jq -er --arg label "$label" '.controls[$label]' "$gold" >reason
    cmp reason err || { echo "wrong diagnosis for $label" >&2; exit 1; }
    n=$((n+1))
done
echo 'Signature, scope and call fixtures, 42 edits, one accepted exchange'

# Recount an observation fixture without asserting a source or archive pin.
gzip -dc "$here/counts.json.gz" >counts
"$bin" report counts >raw
jq -cS . raw >sorted
[ "$(shasum -a 256 sorted|cut -d' ' -f1)" = eb725e02f455192ee7a0bb5908b55249e30beb6af6d2867fecd51d4cbae39d3a ]
jq -c '.[2]|=.[1:]' counts >bad
reject report bad
echo '2,573 signatures and 11,235 calls recounted, omitted routine rejected'

# The complete audit on a synthetic instruction set with the full number of
# declarations, decoders and calls. The expected digests and the text of
# every refusal were recorded with the previous host.
mkdir audit
cd audit
LC_ALL=C awk -f "$here/inventory.awk"
[ "$(shasum -a 256 model|cut -d' ' -f1)" = 6d518c63840776007d8a78f6cd0add834eb933aeb63fad1dcb93579e9e62bd10 ] || {
    echo 'different synthetic inventory' >&2
    exit 1
}
listed() { for n in 0 1 2 3; do jq -Rsc --arg name "sail.$n" '[$name, .]' "$1.$n"; done | jq -cs . >"$2"; }
listed sail files
"$bin" audit files base model spans >out
while read -r part digest; do
    jq -cS ".$part" out >piece
    [ "$(shasum -a 256 piece|cut -d' ' -f1)" = "$digest" ] || { echo "different $part" >&2; exit 1; }
done <<'END'
signatures c90edcb6db79e7df2446c3bf8dcf7bf5ae0ba3b14cbd014e3822bd8c6933c7d3
sites 1b4ea2c14b67dee4f3c4ead34b548aa977aa50843b5ee2ad43b90da4d83d787f
hidden bfb28f9cf1c501db0efa2829c9d9db461196c1268306ac74a9eb62d58f81a598
erased 4876f08ea22a798a810dd1b9dcdf7f1a3228fdb03502b1db0f09578bd08a3244
enums 2a26c5dd24be7ae8decf6b6a9678c8c423d499d5451b1ee14fffc7377c147f6b
cases 2ebb1218a851461aaa1aa64e42fb1569e91936558b63ee5972a157c0b4973699
dimensions 41d505c9b33a9d23984a37483998dddc30573efcff84b2975fde9fb0c34e3a00
END
[ "$(jq 'keys|length' out)" = 7 ]

# Replace the first occurrence of one text and keep every byte range. An
# empty reason stands for a refusal that the host names itself.
count=$(jq length "$here/edits.json")
n=0
while [ "$n" -lt "$count" ]; do
    file=$(jq -r ".[$n][0]" "$here/edits.json")
    for name in sail.0 sail.1 sail.2 sail.3 base model; do cp "$name" "edit-$name"; done
    jq -Rsj --argjson n "$n" --slurpfile edits "$here/edits.json" '$edits[0][$n] as $e | index($e[1]) as $i |
        if $i == null or ($e[1]|length) != ($e[2]|length) then error("edit does not apply") else . end |
        .[:$i] + $e[2] + .[$i+($e[1]|length):]' "$file" >"edit-$file"
    listed edit-sail edited
    reject audit edited edit-base edit-model spans
    jq -r ".[$n][3] | select(. != \"\")" "$here/edits.json" | cmp - err || {
        echo "wrong refusal of audit edit $n" >&2
        exit 1
    }
    n=$((n+1))
done
[ "$n" = 20 ]
head -c 1000000 model >short
reject audit files base short spans
echo '2,573 signatures, 3,909 decoders and 5 dimensions audited, 21 changed inventories refused'
finished=yes
