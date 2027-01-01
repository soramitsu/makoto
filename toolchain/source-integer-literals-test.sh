#!/bin/sh
# Compare std::integer_literal with its linked byte scripts with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/integer-literals
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-literals.XXXXXXXX")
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
# The package resolver and receipt checker each receive a real import.
printf '%s\n' 'use std::integer_literal::unsigned;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
# Each bytes revision has its own resolved input and independent S0 archive.
source=$(digest < "$work/input")
case "$source" in
    b7aaef869af509be883758869f7ab446deed0dcd74331ffa18b89ca1d3ca5f98)
        seed=44bc11486a59235602d6b2bd9a2948f3f0e8f1405c3c2fe5e41654129793429f
        archive=6e3ce58645d8c440ab3df99a3b9289fc3a19c4680d8a90d0723ba3e051ad35ae
        imported_count=416 ;;
    2dfd7b9cffb1d50ad641f8e58c36080b4e8306339d90726bd91fc2726e41c364)
        seed=b57f7f8fa67b3d62c3105d8c41b308f527a3bec9f57b29522bd91cc09fda8d13
        archive=6495dd415f4f1fdbb1625079a8a75595e2a8ea1705584a2fe74047848d5963ef
        imported_count=478 ;;
    839bf1bb39d495d598fd89eb7bc8b51ca08f05f8a9c7301cfa68a66940d9a690)
        seed=6688d55497741b575cb658187bfd076543ba07cfb51b170c0de07e90529ec9a6
        archive=142a73a4c189ee2cf50ceb47fa8e1ea80eda4e299edb387c04159d29266e1140
        imported_count=638 ;;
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
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1306}' "$work/evidence")" = 2
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_bytes::concat_length#d.lemma.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the linked lemma open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_bytes::concat_length#d.lemma.1' "$work/diagnostic" > /dev/null
sed 's/"method":1306}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1306}/"method":01306}/' "$work/evidence" > "$work/padded"
sed 's/"method":1306}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1306}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1306}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1306}/"method":2}/' "$work/evidence" > "$work/binder"
for bad in other padded unknown previous wrong_goal extra unreduced binder; do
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

# Explicit companion files let each mutation keep its own S0 identity.
variant() {
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    printf '%s\n' 'mod integer_literal;' 'mod bytes;' 'use integer_literal::unsigned;' 'fn main() {}' > "$dir/src/main.mkt"
    sed 's/use std::bytes::/use bytes::/' "$standard/integer_literal.mkt" | sed "$2" > "$dir/src/integer_literal.mkt"
    sed "$3" "$standard/integer_literal.spec.mkt" > "$dir/src/integer_literal.spec.mkt"
    cp "$standard/bytes.mkt" "$standard/bytes.spec.mkt" "$standard/bytes.proof.mkt" "$dir/src/"
    if test "$1" != baseline && cmp -s "$work/cases/baseline/src/integer_literal.mkt" "$dir/src/integer_literal.mkt" &&
        cmp -s "$standard/integer_literal.spec.mkt" "$dir/src/integer_literal.spec.mkt"; then
        echo "Unchanged $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant binding '' 's/Some(n) => text.len() > 0 && n >= 0/Some(count) => text.len() > 0 \&\& count >= 0/'
variant spelling '' 's/18446744073709551616/18446744073709551616BigInt/g'
variant radix 's/base/radix/g' ''
variant local 's/let d = digit/let value = digit/;s/d >= base/value >= base/;s/d != 0/value != 0/;s/d as BigInt/value as BigInt/' ''
variant helper 's/digit/byte_digit/g' ''
variant negative '' '/0X_1_/s/Some(18446744073709551616)/Some(-18446744073709551616)/'
variant polarity '' '/18_446_/s/admits Some/forbids Some/'
variant empty '' 's/unsigned(b"") admits None/unsigned(b"") admits Some(18446744073709551616)/'
variant small '' 's/admits Some(11)/admits Some(-11)/'
variant before_zero '' 's/unsigned(b"") forbids Some/unsigned(b"") admits Some/'
variant returned 's/if separator || n < 0/if separator || n > 0/' ''
refuse machine '' 's/18446744073709551616/18446744073709551616u64/'
refuse positive '' 's/18446744073709551616/+18446744073709551616/'
refuse malformed '' 's/18446744073709551616/--18446744073709551616/'
refuse extra '' 's/Some(18446744073709551616)/Some(18446744073709551616, 1)/'
refuse missing '' 's/Some(18446744073709551616)/Some()/'
refuse signed '' 's/18446744073709551616/18446744073709551616i128/'
refuse wrong_type '' 's/Option<BigInt>/Option<BigUint>/'
refuse wrong_operand 's/d as BigInt/unknown as BigInt/' ''
refuse wrong_helper 's/digit(text/unknown(text/' ''
refuse mixed 's/2usize/2u64/' ''
refuse untyped 's/0usize/0/' ''
refuse missing_call 's/digit(text\[i\])?/digit(text[i])/' ''
refuse wrong_projection 's/Option<u8>/Option<u64>/' ''
refuse bad_digit 's/Option<u8>/Option<u16>/' ''
refuse unknown_binder '' 's/Some(n) =>/Some(x) =>/'

# The carried source predates the additional byte examples, and the
# linear search came after both. The same assertion edits have the same
# goal hashes in all three source inventories.
bytes=$(cat "$standard/bytes.mkt" "$standard/bytes.spec.mkt" "$standard/bytes.proof.mkt" | digest)
case "$bytes" in
    8b10a71560950a0900046672db7c39b87634d29b28213d9ddd82744639d4af00)
        pins=$fixtures/pins-carried
        claim_count=416 ;;
    a362f7c71a86affe66df32689e569466ad3be465dfcea3f38322b3bdd9eb7340)
        pins=$fixtures/pins
        claim_count=478 ;;
    64b2da6f861792eedf25c99dd7cc4a7af8208002987274f46641638a985fd52f)
        pins=$fixtures/pins-linear
        claim_count=638 ;;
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
        grep -Fx "Cannot replay $key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$pins"
test "$verified" = 6
test "$refused" = 6
echo "Replayed $imported_count imported claims and $claim_count claims in each of six explicit packages. Rejected six false claims and 15 unsupported inputs."
