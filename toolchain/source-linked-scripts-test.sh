#!/bin/sh
# Compare a nonempty proof script in the second module with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/linked-scripts
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linked-scripts.XXXXXXXX")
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
printf '%s\n' 'mod test;' 'use std::bytes::find;' 'fn main() {}' > "$pkg/src/main.mkt"
printf '%s\n' 'pub fn echo(n: u64) -> u64 { n }' > "$pkg/src/test.mkt"
printf '%s\n' 'pub fn echo(n: u64) -> u64 ensures result == n;' 'example echo(1) == 1;' 'example echo(2) != 3;' > "$pkg/src/test.spec.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
# Each bytes revision has its own resolved input and independent S0 archive.
source=$(digest < "$work/input")
case "$source" in
    60a4c4db6fcd6e6afbea599f57c5fc0b4319965bdef6638e59fee2f51bc9fd76)
        seed=aeb70a7f61f0c3d38112daafd1af803a559bbc2724c423779000899be40850c9
        archive=0075e0645a00d851cbd3d5d3551030a9cc899a0ed7b7c796c3b69cf48628118b
        imported_count=346 ;;
    0faf1666ff3e32a9d5a31f23b95ec52a443657a9605e391543a5ff6f204f96f4)
        seed=b1e4548a5cb657fc57ce3c3ec9d86a01efbf4cdd908212f3fbc789a5293da39f
        archive=be4f24cc30d81bc26553f465d678df9bbb8541dc556f15f84295dc5d06d687b6
        imported_count=408 ;;
    71d4eacae32f6ddec7483fe65180b5b07d0118477fe16c0a6290c7f2d514076b)
        seed=9e57694b8b4efc7d91ed13cc15400236ed1ef57533fec1ea7ada8ebfff46eee7
        archive=13d7fb7f77c2925cdef139d0c642948e7a3387dbdbce86ecce3fe9dd66da00a4
        imported_count=568 ;;
    *)
        echo "Unexpected imported source $source" >&2
        exit 1 ;;
esac
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s %s\n' \
    "$seed" "$source" "$archive" "$imported_count" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx "$2 declared source payload proofs independently replayed." "$work/verified" > /dev/null
}
check "$pkg" "$imported_count"
cp "$work/evidence" "$work/imported"
# Withhold an assertion or substitute a method for a different list law.
sed '/__std_bytes::extend#s3.assert.1/d' "$work/evidence" > "$work/short"
sed 's/"method":1246}/"method":1247}/' "$work/evidence" > "$work/other"
for bad in other short; do
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/$bad"
done
for action in build build-checked; do
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/evidence" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/direct.c"
    test -s "$work/verified.c"
    cmp "$work/direct.c" "$work/verified.c"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other" "--$action"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short" "--$action"
done

variant() {
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    cp "$pkg/src/test.mkt" "$pkg/src/test.spec.mkt" "$dir/src/"
    printf '%s\n' 'mod test;' 'mod bytes;' 'use bytes::find;' 'fn main() {}' > "$dir/src/main.mkt"
    cp "$standard/bytes.spec.mkt" "$dir/src/"
    sed "$2" "$standard/bytes.proof.mkt" > "$dir/src/bytes.proof.mkt"
    sed "$3" "$standard/bytes.mkt" > "$dir/src/bytes.mkt"
    case $1 in
        moved) mv "$dir/src/bytes.proof.mkt" "$dir/src/test.proof.mkt" ;;
        shadow) cp "$dir/src/bytes.proof.mkt" "$dir/src/test.proof.mkt" ;;
        absent) rm "$dir/src/bytes.proof.mkt" ;;
    esac
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant wrong_split 's/assert p == i;/assert p != i;/' ''
variant wrong_length 's/assert xs.subrange(p, p + ys.len()).len() == ys.len();/assert xs.subrange(p, p + ys.len()).len() != ys.len();/' ''
refuse absent '' ''
refuse moved '' ''
refuse shadow '' ''
refuse unsupported 's/sub_index(xs, p,/unknown(xs, p,/' ''
refuse arity 's/sub_index(xs, p,/sub_index(xs,/' ''
refuse expression 's/sub_index(xs, p,/sub_index(unknown, p,/' ''
refuse statement 's/assert p == i;/assume p == i;/' ''
refuse missing 's/assert p == i;//' ''
refuse nested 's/if p < i/if z < i/' ''
refuse bad_view '' 's/extend(data@/extend(data/'
refuse bad_name '' 's/different(data@/other(data@/'
refuse bad_call '' 's/extend(data@/extend(other@/'
refuse stale '' 's/extend(data@, needle@, start as int, i as int)/extend(data@, needle@, i as int)/;s/extend(data@, needle@, at as int, at as int)/extend(data@, needle@, at as int)/'
refuse wrong_kind 's/lemma different(xs: Seq<u8>/lemma different(xs: Seq<usize>/' ''
refuse extra 's/assert p == i;/assert p == i; assume false;/' ''

# The carried source predates the additional byte examples, and the
# linear search came after both. The same assertion edits have the same
# goal hashes in all three source inventories.
bytes=$(cat "$standard/bytes.mkt" "$standard/bytes.spec.mkt" "$standard/bytes.proof.mkt" | digest)
case "$bytes" in
    8b10a71560950a0900046672db7c39b87634d29b28213d9ddd82744639d4af00)
        pins=$fixtures/pins-carried
        claim_count=346 ;;
    a362f7c71a86affe66df32689e569466ad3be465dfcea3f38322b3bdd9eb7340)
        pins=$fixtures/pins
        claim_count=408 ;;
    64b2da6f861792eedf25c99dd7cc4a7af8208002987274f46641638a985fd52f)
        pins=$fixtures/pins-linear
        claim_count=568 ;;
    *)
        echo "No independent source inventory for std::bytes $bytes" >&2
        exit 1 ;;
esac

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = "$claim_count"
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir" "$count"
        if test "$name" = baseline; then
            cp "$work/evidence" "$work/original"
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/imported"
        else
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/original"
        fi
        verified=$((verified+1))
    else
        test "$status" = 3
        reject 3 source-payload-candidate-v2 "$dir"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        reject 3 issue-payload-v2 "$dir" "$work/expected"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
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
                if ($12 in changed) $8 = changed[$12]
                print
            }
        ' "$fixtures/changes" "$work/original" > "$work/rebound"
        reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
        # Search can reprove the earlier goal using another method. The
        # supplied method still requires the original branch equality.
        if test "$name" = wrong_split; then key=bytes::extend#s0.assert.1; fi
        grep -Fx "Cannot replay $key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$pins"
test "$verified" = 1
test "$refused" = 2
echo "Replayed $imported_count imported and $claim_count explicit linked claims. Rejected two false assertions and 15 unsupported scripts or calls."
