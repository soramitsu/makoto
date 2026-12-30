#!/bin/sh
# Check the byte model and replay of the load, store and append proofs
# against the independent bootstrap inventories in source order.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/little-endian
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-little-endian.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/diagnostic" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/diagnostic" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
# A real import uses the standard library embedded by the package manager.
printf '%s\n' 'use std::little_endian::load16;' 'fn main() {}' > "$pkg/src/main.mkt"
seed=34a5afd4a84fdcbc4f5efa6c30dd4d38d253214996444082d80c6f5791a25f57
source=535c48239358825b91e9cd86a5f0ad867fadbf0a967665d7402877a24cdb058a
archive=f46880d277b3ec6a19838cfd05c3d8adfac27a792907457722a84ad436e4ed20
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 322\n' "$seed" "$source" "$archive" > "$work/expected"

check() {
    "$driver" lock "$1" > "$work/lock"
    "$driver" locked "$1" "$work/lock" > "$work/input"
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
    cmp "$work/lock" "$work/extracted"
    test "sha256:$(digest < "$work/input")" = "$(cut -d' ' -f3 "$work/pin")"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '322 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
    test "$(wc -l < "$work/evidence" | tr -d ' ')" = 322
    test "$(sed -n '59p' "$work/evidence" | grep -c '"method":1292}')" = 1
    test "$(sed -n '230p' "$work/evidence" | grep -c '"method":1293}')" = 1
    test "$(sed -n '264p;268p;272p;276p;280p;282p' "$work/evidence" | grep -c '"method":1294}')" = 6
    for action in build build-checked; do
        "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$1" "$work/lock" > "$work/direct.c"
        test -s "$work/verified.c"
        cmp "$work/direct.c" "$work/verified.c"
    done
}
check "$pkg"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_little_endian::appended_size#d.lemma.1' "$work/diagnostic" >/dev/null
cp "$work/evidence" "$work/imported"
for edit in '59s/1292}/1294}/' '59s/1292}/01292}/' '230s/1293}/1292}/' \
    '264s/1294}/1295}/' '268s/1294}/1}/' '272s/1294}/1293}/' '276s/1294}/65535}/' \
    '280s|selection/2|selection/1|' '282s/example22/example21/' '282d' '$d'; do
    sed "$edit" "$work/imported" > "$work/other"
    if cmp -s "$work/imported" "$work/other"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other" --build-checked
done

variant() {
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    printf '%s\n' 'mod endian;' 'use endian::load16;' 'fn main() {}' > "$dir/src/main.mkt"
    cp "$standard/little_endian.proof.mkt" "$dir/src/endian.proof.mkt"
    sed "$2" "$standard/little_endian.mkt" > "$dir/src/endian.mkt"
    sed "$3" "$standard/little_endian.spec.mkt" > "$dir/src/endian.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/little_endian.mkt" "$dir/src/endian.mkt" &&
        cmp -s "$standard/little_endian.spec.mkt" "$dir/src/endian.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
variant baseline '' ''
variant spaces 's/if start >/if  start >/' ''
variant prefix '' 's/=> \[9, 1, 2, 8\]/=> [7, 1, 2, 8]/'
variant suffix '' 's/7, 8, 9\], 1, 0x08/7, 8, 0], 1, 0x08/'
variant swapped '' 's/=> \[9, 1, 2, 3, 4\]/=> [9, 2, 1, 3, 4]/'
variant maximum '' 's/=> \[255u8; 8\], 0, u64::MAX/=> [254u8; 8], 0, u64::MAX/'
variant word '' 's/, 1, 0x0201)/, 1, 0x0102)/'
variant offset '' 's/start + 7\] as int/start + 6] as int/'
variant factor '' 's/72057594037927936;/72057594037927935;/'
variant append '' 's/ + 8 \* words.len()/ + 7 * words.len()/'
variant short '' 's/\[7u8; 8\] => \[7u8; 8\]/[7u8; 8] => [0u8; 8]/'

# Rebind the changed statements to independent S0 hashes in source order.
# None of these cases should fail just because an old hash was supplied.
verified=0
refused=0
while read -r name log input archive count; do
    dir=$work/cases/$name
    test "$count" = 322
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    case $name in
    baseline|spaces)
        check "$dir"
        if test "$name" = baseline; then cp "$work/evidence" "$work/original"; fi
        verified=$((verified+1))
        ;;
    *)
        reject 3 source-payload-candidate-v2 "$dir"
        grep '^Cannot establish ' "$work/diagnostic" > /dev/null
        base=sha256:$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
        awk -F'"' -v name="$name" -v base="$base" '
            BEGIN { OFS = FS }
            NR == FNR {
                split($0, row, " ")
                if (row[1] == name) changed[row[2]] = row[3]
                next
            }
            {
                $4 = base
                if (FNR in changed) { $8 = changed[FNR]; count++ }
                print
            }
            END { if (!count) exit 1 }
        ' "$fixtures/changes" "$work/original" > "$work/rebound"
        reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
        grep '^Cannot replay ' "$work/diagnostic" > /dev/null
        refused=$((refused+1))
        ;;
    esac
done < "$fixtures/pins"
test "$verified" = 2
test "$refused" = 9
echo 'Replayed 322 little-endian proofs per package, matched six builds and rejected nine false programs and 11 changed receipts.'
