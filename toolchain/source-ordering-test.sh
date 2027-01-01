#!/bin/sh
# Replay the standard comparison traits and their qualified method names against
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/ordering
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ordering.XXXXXXXX")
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
printf '%s\n' 'use std::cmp::Ordering;' 'fn main() {}' > "$pkg/src/main.mkt"
seed=f1c68f3e16e2689a06955081f3841d8a122cbbab481fd35af09ca6466f540486
source=56fff619a6f39bb55be437d81301c3d05c855a0f0cf6b9bc829531b4c63aeb03
archive=c4ab78f397822fced7a8497efce3155e952529ba688761b80f0c2f06c38e2d47
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 15\n' "$seed" "$source" "$archive" > "$work/expected"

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
    grep -Fx '15 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
    test "$(wc -l < "$work/evidence" | tr -d ' ')" = 15
    test "$(sed -n '5,6p' "$work/evidence" | grep -c '"method":1256}')" = 2
    for action in build build-checked; do
        "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$1" "$work/lock" > "$work/direct.c"
        test -s "$work/verified.c"
        cmp "$work/direct.c" "$work/verified.c"
    done
}
check "$pkg"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_cmp::<u64 as __std_cmp::Ord>::cmp#s8.postcondition.1' "$work/diagnostic" >/dev/null
cp "$work/evidence" "$work/imported"
for edit in '1s/ as /  as /' '1s/ as / as  /' '1s/ as / is /' '1s/<u64/<u32/' \
    '1s/ as __std_cmp/ as other/' '1s/Ord>/Eq>/' '1s/lemma.1/lemma.01/' \
    '5s/1256}/01256}/' '5s/1256}/1}/' '5s/1256}/65535}/' '5s|selection/2|selection/1|' \
    '5s/postcondition.1/postcondition.2/' '5s/#s8/#s9/' '5d' '$d'; do
    sed "$edit" "$work/imported" > "$work/other"
    if cmp -s "$work/imported" "$work/other"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other" --build-checked
done

# The explicit module has a name distinct from the comparison method.
variant() {
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    printf '%s\n' 'mod ordering;' 'use ordering::Ordering;' 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/cmp.mkt" > "$dir/src/ordering.mkt"
    sed "$3" "$standard/cmp.spec.mkt" > "$dir/src/ordering.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/cmp.mkt" "$dir/src/ordering.mkt" &&
        cmp -s "$standard/cmp.spec.mkt" "$dir/src/ordering.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
variant baseline '' ''
variant spaces 's/if self </if  self </' ''
variant swapped 's/self < other/self > other/' ''
variant nonstrict 's/self < other/self <= other/' ''
variant first 's/Ordering::Less/Ordering::Greater/' ''
variant last 's/Ordering::Equal/Ordering::Less/' ''
variant less '' 's/self != other/self == other/'
variant equal '' 's/(self == other)/(self != other)/'
variant wrong_case '' 's/== Ordering::Less/== Ordering::Greater/'
variant wrong_example '' 's/(7, 9) ==/(7, 9) !=/'
variant wrong_clone '' 's/(7) == 7/(7) == 9/'

# Rebind the changed statements to independent S0 hashes in source order.
# None of these cases should fail just because an old hash was supplied.
verified=0
refused=0
while read -r name log input archive count; do
    dir=$work/cases/$name
    test "$count" = 15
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
echo 'Replayed 15 comparison proofs per package, matched six builds and rejected nine false programs and 15 malformed receipts.'
