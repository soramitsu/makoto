#!/bin/sh
# Verify live cost::loss checkpoint files through the independent inspector.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checkpoint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    "$search" "$@" </dev/null > "$tmp/out"
}
report() {
    "$inspect" learn --inspect "$1" --json > "$tmp/report"
    grep -Fq '"item":"cost::loss"' "$tmp/report"
    grep -Fq "\"evaluations\":$2," "$tmp/report"
}
refuse() {
    expected=$1
    shift
    status=0
    "$search" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$expected" ] || [ ! -s "$tmp/error" ]; then
        echo "Expected status $expected with a diagnostic for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# The hard link observes the previous inode through a successful replacement.
whole="$tmp/whole.json"
part="$tmp/in progress.json"
run --probes 12 --save "$whole"
grep -Fq '"best":{"input":["-1606938044258990275541962092341162602522202993782792835301393"],"value":"340282366920938463463374607431768211463"}' "$tmp/out"
report "$whole" 12
grep -Fq '"domain":{"kind":"box","max":[null],"min":[null]}' "$tmp/report"
run --probes 3 --save "$part"
report "$part" 3
cp "$part" "$tmp/before"
ln "$part" "$tmp/original"
run --probes 9 --resume "$part"
cmp "$tmp/before" "$part"
[ "$part" -ef "$tmp/original" ]
run --probes 9 --resume "$part" --save "$part"
grep -Fq '"evaluations":9,"reused":3,"outside_domain":0,"rechecks":1' "$tmp/out"
cmp "$tmp/before" "$tmp/original"
cmp "$whole" "$part"

# Refuse a failed staged write even when the error surfaces only on
# close. Keep the original bytes and leave no sibling behind.
[ "$(wc -c < "$part")" -gt 1024 ]
(
    trap '' XFSZ
    ulimit -f 1
    refuse 1 --probes 1 --resume "$part" --save "$part"
)
cmp "$whole" "$part"

# An empty checkpoint fits but the final observations do not. A search
# must leave a readable checkpoint and withhold its success output.
late_failure() {
    file=$1
    shift
    (
        trap '' XFSZ
        ulimit -f 1
        umask 000
        refuse 1 --probes 12 --save "$file" "$@"
    )
    [ ! -s "$tmp/out" ]
    [ -s "$file" ] && [ "$(find "$file" -perm 0600 -print)" = "$file" ] || exit 1
    "$inspect" learn --inspect "$file" --json > "$tmp/report"
    grep -Fq '"item":"cost::loss"' "$tmp/report"
}
late_failure "$tmp/unfinished"

# A completed new save follows the umask. The unfinished file above and
# an existing private history below must stay private even under umask 000.
for mask in 000 027 077; do
    case "$mask" in 000) mode=0666 ;; 027) mode=0640 ;; 077) mode=0600 ;; esac
    new="$tmp/new-$mask"
    ( umask "$mask"; run --probes 3 --save "$new" )
    [ "$(find "$new" -perm "$mode" -print)" = "$new" ]
    cmp "$tmp/original" "$new"
done

# Only one writer can claim a fresh destination. Either result must
# be a complete independently readable checkpoint.
"$search" --probes 3 --save "$tmp/race" > "$tmp/a" 2> "$tmp/a.err" &
a=$!
"$search" --probes 12 --save "$tmp/race" > "$tmp/b" 2> "$tmp/b.err" &
b=$!
first=0 second=0
wait "$a" || first=$?
wait "$b" || second=$?
case "$first,$second" in
    0,1) cmp "$tmp/original" "$tmp/race" && [ -s "$tmp/b.err" ] || exit 1 ;;
    1,0) cmp "$whole" "$tmp/race" && [ -s "$tmp/a.err" ] || exit 1 ;;
    *) echo "Expected one successful first publication, got $first and $second" >&2; exit 1 ;;
esac

# FLOOR + CENTER_SIGNED is the cost at the first input on the open line.
zero=1606938044258990275542302374708083540985666368390224603512856
target="$tmp/target.json"
run --probes 12 --at-most "$zero" --save "$target"
report "$target" 1
grep -Fq "\"observations\":[{\"input\":[\"0\"],\"value\":\"$zero\"}]" "$tmp/report"
run --probes 9 --at-most "$zero" --resume "$target" --save "$tmp/settled"
grep -Fq '"evaluations":0,"reused":1,"outside_domain":0,"rechecks":1,"stop":"target"' "$tmp/out"
cmp "$target" "$tmp/settled"

# With a nonzero target the first extrapolation reaches the minimum of
# cost::loss. Check the actual call count and the independent trace.
floor=340282366920938463463374607431768211463
minimum="$tmp/minimum.json"
run --item cost::loss --probes 32 --at-most "$floor" --save "$minimum"
grep -Fq '"evaluations":3,"reused":0,"outside_domain":0,"rechecks":0,"stop":"target"' "$tmp/out"
report "$minimum" 3
grep -Fq '"input":["-1606938044258990275541962092341162602522202993782792835301393"],"value":"340282366920938463463374607431768211463"' "$tmp/report"

# Pin the line to zero. Reopening it must recover all eleven excluded rows.
run --probes 2 --resume "$part" --save "$part" --bounds '[[0,0]]'
report "$part" 1
grep -Fq '"domain":{"kind":"box","max":["0"],"min":["0"]}' "$tmp/report"
"$inspect" learn --inspect "$part" > "$tmp/table"
[ "$(grep -c '^outside ' "$tmp/table")" -eq 11 ]
run --probes 2 --resume "$part" --save "$part" --bounds '[[null,null]]'
report "$part" 14
grep -Fq '"outside_domain":[]' "$tmp/report"

# Pool digest covers the ordered JSON values, independent of whitespace.
# The digest fixture was computed over "makoto.source.v1\0" and the compact array.
inputs="$tmp/candidates.json"
pool="$tmp/pool.json"
printf '%s\n' '[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]' > "$inputs"
late_failure "$tmp/unfinished-pool" --inputs "$inputs"
printf '%s\n' '[[4], [-9], ["-77777777777777777777777"], [0], [12]]' > "$inputs"
run --inputs "$inputs" --probes 2 --save "$pool"
report "$pool" 2
grep -Fq '"digest":"sha256:0451823547bb61f90baaf2ee2d8725be2dfd5559f07a604983d5a3e5f086507d"' "$tmp/report"
printf '%s\n' '[[4],[-9],["-77777777777777777777777"],[0],[12]]' > "$inputs"
run --inputs "$inputs" --probes 2 --resume "$pool" --save "$pool"
grep -Fq '"evaluations":2,"reused":2,"outside_domain":0,"rechecks":1' "$tmp/out"
run --inputs "$inputs" --probes 2 --resume "$pool" --save "$pool"
grep -Fq '"index":2},"evaluations":1,"reused":4,"outside_domain":0,"rechecks":1,"stop":"exhausted"' "$tmp/out"
run --inputs "$inputs" --probes 6 --save "$tmp/uninterrupted"
cmp "$pool" "$tmp/uninterrupted"
for i in 0 1 2 3 4; do [ "$(grep -c "^{\"index\":$i," "$pool")" -eq 1 ]; done
refuse 1 --probes 2 --resume "$pool"
refuse 1 --probes 2 --resume "$whole" --inputs "$inputs"
refuse 2 --probes 1 --inputs "$inputs" --bounds '[[null,null]]'
printf '%s\n' '[[4],[-9],["-77777777777777777777777"],[0],[13]]' > "$inputs"
refuse 1 --probes 1 --inputs "$inputs" --resume "$pool" --save "$pool"
cmp "$pool" "$tmp/uninterrupted"
for bad in '[]' '[[1]]' '[[0],[]]' '[[1,2],[0]]' '[[4],["\u0034"]]' '[[3.5],[0]]' '[[null],[0]]' \
    '[[0],["-0"]]' '[[123],["+000123"]]' '[[0],[18446744073709551616]]'; do
    printf '%s\n' "$bad" > "$inputs"
    refuse 1 --probes 1 --inputs "$inputs" --save "$tmp/rejected"
    [ ! -e "$tmp/rejected" ]
done
awk 'BEGIN { printf "[[0]"; for(i=1; i<4097; i++) printf ",[%d]", i; print "]" }' > "$inputs"
refuse 1 --probes 1 --inputs "$inputs"
printf '%s\n' '[["-001"],["+0004"]]' > "$inputs"
run --inputs "$inputs"
grep -Fq '"input":["-1"]' "$tmp/out"
grep -Fq '"evaluations":2,"reused":0,"outside_domain":0,"rechecks":0,"stop":"exhausted"' "$tmp/out"

# Each mutation starts from a single saved row, so a forged cost will
# necessarily be the one remeasured. The refused file must survive intact.
alter() {
    sed "$1" "$target" > "$tmp/changed"
    if cmp -s "$target" "$tmp/changed"; then echo "Mutation had no effect: $1" >&2; exit 1; fi
    cp "$tmp/changed" "$tmp/input"
    refuse 1 --probes 1 --resume "$tmp/input" --save "$tmp/input"
    cmp "$tmp/changed" "$tmp/input"
}
alter 's/"teacher_model": "[^"]*"/"teacher_model": "sha256:1234"/'
alter 's/"output_type": "BigInt"/"output_type": "BigUint"/'
alter 's/"value":"[0-9]*"/"value":"-1"/'
alter '$d'

printf 'unrelated\n' > "$tmp/other"
cp "$tmp/other" "$tmp/keep"
refuse 1 --probes 1 --save "$tmp/other"
refuse 1 --probes 1 --resume "$whole" --save "$tmp/other"
cmp "$tmp/other" "$tmp/keep"
ln -s "$target" "$tmp/link"
refuse 1 --probes 1 --resume "$tmp/link" --save "$tmp/link"
[ -L "$tmp/link" ]
cmp "$target" "$tmp/settled"
mkdir "$tmp/dir"
refuse 1 --probes 1 --save "$tmp/dir"
[ -d "$tmp/dir" ]
refuse 1 --probes 1 --save "$tmp/absent/"
[ ! -e "$tmp/absent" ]
refuse 1 --probes 1 --save "$tmp/missing/output"
refuse 1 --probes 1 --save "$tmp/dir/."
refuse 1 --probes 1 --save "$tmp/dir/.."
refuse 2 --probes 0
refuse 2 --probes 1025
refuse 2 --probes 1 --save --resume
refuse 2 --probes 1 --probes 2
refuse 2 --probes 1 --bounds '[[1,0]]'
refuse 2 --probes 1 --bounds '[[null,null],[0,1]]'
chmod 600 "$part"
( umask 000; run --probes 1 --resume "$part" --save "$tmp/./in progress.json" )
[ "$(find "$part" -perm 0600 -print)" = "$part" ]
run --probes 1024 --bounds '[["+0000","-0"]]' --at-most "+$zero"
grep -Fq '"evaluations":1,"reused":0,"outside_domain":0,"rechecks":0,"stop":"target"' "$tmp/out"
refuse 1 --probes 1 --resume "$tmp/missing"
refuse 2 --probes 1 --save
refuse 2 --probes 1 --unknown
for file in "$tmp"/.mkt-* "$tmp"/.mkt2-*; do
    if [ -e "$file" ] || [ -L "$file" ]; then echo "Left a staging file $file" >&2; exit 1; fi
done
echo 'Live checkpoints, resumed searches, changed bounds and refusal checks passed.'
