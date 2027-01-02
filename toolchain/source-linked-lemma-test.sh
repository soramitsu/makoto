#!/bin/sh
# Compare std::word_search and the linked little-endian lemma with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 4
standard=$3
current=$4
fixtures=$(dirname "$0")/maintainer/linked-lemma
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linked-lemma.XXXXXXXX")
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
printf '%s\n' 'use std::word_search::find_le32;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=ea15ab3f3ae27f14cf284d21702e15348c060501eeda4ab7a2f072c1853d42b3
source=cbaacd7a92d0ca6d2a55e7d3631c3ab6ee93dc5c783445c9692d5705249ef53d
archive=2d4dedf3c07ec137c7d6fdec62847e10fed588341e2c0479c7ac1d1c30c80a53
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 344\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '344 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
record=$(awk '$1 == "word_search"' "$(dirname "$0")/maintainer/standard-payloads")
test "$record" = "word_search find_le32 $(digest < "$work/evidence") $(cat "$work/pin")"
# Require fresh evidence for the import that now includes find_sorted64.
(derive=$current/makoto-derive; reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/evidence")
sh "$(dirname "$0")/source-module-examples.sh" "$current/makoto-package" "$pkg" "$work" 57
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1242}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_little_endian::appended_size#d.lemma.1' "$work/diagnostic" > /dev/null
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
grep -Fx 'Cannot replay __std_little_endian::appended_size#d.lemma.1' "$work/diagnostic" > /dev/null
sed 's/"method":1242}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1242}/"method":01242}/' "$work/evidence" > "$work/padded"
sed 's/"method":1242}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1242}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1242}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1242}/"method":2}/' "$work/evidence" > "$work/binder"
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

# The linked lemma pins predate find_sorted64. Recover the exact module
# from the verified import and restore its original qualified path.
sed '1,/^#file __std_word_search$/d; /^#file /,$d; s/^use __std_little_endian::/use std::little_endian::/' \
    "$work/input" | sed '$d' > "$work/word_search.mkt"
sed '1,/^#spec __std_word_search$/d; /^#spec /,$d' "$work/input" | sed '$d' > "$work/word_search.spec.mkt"
for file in word_search.mkt word_search.spec.mkt; do
    cmp "$work/$file" "$(dirname "$0")/source-pinned/standard/$file"
done

# Explicit companion files let each mutation keep its own S0 identity.
variant() {
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    module=little_endian
    if test "$1" = owner; then module=words; fi
    printf '%s\n' 'mod word_search;' "mod $module;" 'use word_search::find_le32;' 'fn main() {}' > "$dir/src/main.mkt"
    search=$work
    if test "$1" = current; then search=$standard; fi
    sed "s/std::little_endian::/$module::/" "$search/word_search.mkt" > "$dir/src/word_search.mkt"
    sed "$2" "$search/word_search.spec.mkt" > "$dir/src/word_search.spec.mkt"
    sed "$3" "$standard/little_endian.mkt" > "$dir/src/$module.mkt"
    cp "$standard/little_endian.spec.mkt" "$dir/src/$module.spec.mkt"
    proof=$dir/src/$module.proof.mkt
    sed "$4" "$standard/little_endian.proof.mkt" > "$proof"
    case $1 in
        wrong_owner) mv "$proof" "$dir/src/word_search.proof.mkt" ;;
        missing) rm "$proof" ;;
        shadow) cp "$proof" "$dir/src/word_search.proof.mkt" ;;
        owner|baseline|current) ;;
        *) if cmp -s "$dir/src/word_search.spec.mkt" "$search/word_search.spec.mkt" &&
                cmp -s "$dir/src/$module.mkt" "$standard/little_endian.mkt" &&
                cmp -s "$proof" "$standard/little_endian.proof.mkt"; then
                echo "No mutation for $1" >&2
                exit 1
            fi ;;
    esac
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant current '' '' ''
sh "$(dirname "$0")/source-module-examples.sh" "$current/makoto-package" "$dir" "$work" 57
variant baseline '' '' ''
variant owner '' '' ''
variant rename '' 's/appended_size/appended_len/g' 's/appended_size/appended_len/g'
variant prefix '' '' 's/prefix/left_seq/g'
variant field '' '' 's/field/right_seq/g'
variant spelling 's/0xff0000ff/4278190335/' '' ''
variant wrong_length '' '' 's/prefix.len() + field.len()/prefix.len() + 1/'
variant wrong_factor '' '' 's/prefix.concat(field)/prefix.concat(prefix)/'
variant wrong_sum '' '' 's/+ field.len()/+ prefix.len()/'
variant outside 's/Some(4)/Some(5)/' '' ''
variant before_start 's/Some(1)/Some(0)/' '' ''
variant polarity 's/forbids Some(0)/admits Some(0)/' '' ''
refuse wrong_owner '' '' ''
refuse missing '' '' ''
refuse shadow '' '' ''
refuse unresolved '' 's/appended_size/other_size/' ''
refuse renamed '' '' 's/appended_size/other_size/'
refuse missing_view '' 's/field@/field/' ''
refuse bad_view '' 's/field@/unknown@/' ''
refuse wrong_type '' '' 's/Seq<u8>/Seq<u64>/'
refuse bad_param '' '' 's/field: Seq<u8>/field: u64/'
refuse wrong_name '' '' 's/field: Seq<u8>/bytes: Seq<u8>/'
refuse wrong_arity '' 's/out@, field@/field@/' ''
refuse extra_arg '' 's/out@, field@/out@, field@, field@/' ''
refuse extra_goal '' '' 's/{}/{ assert(false); }/'
refuse unknown_fn '' '' 's/concat/append/'
refuse incomplete '' '' 's/{}//'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 344
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir"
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
done < "$fixtures/pins"
test "$verified" = 6
test "$refused" = 6
echo 'std::word_search and 6 explicit packages replayed 344 claims each. Six false goals and 15 unsupported inputs were rejected.'
