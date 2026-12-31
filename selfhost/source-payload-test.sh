#!/bin/sh
# Exercise the payload source profile against std/symbolic_bytes and
# independent S0 identities. The reader receives only source, a pin and
# method receipts. No S0 executable or claim archive is needed here.
set -eu
export LC_ALL=C
derive=${1:?expected path to makoto-derive}
case $derive in
    /*) ;;
    */*) derive=$PWD/$derive ;;
    *) derive=$(command -v "$derive") ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
standard=$(CDPATH='' cd "${2:-$here/../std}" && pwd -P)
fixtures=$here/maintainer/source-payload
driver=
if test "$#" = 3; then
    driver=$(CDPATH='' cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
    test -x "$driver"
fi
test "$#" -le 3
tmp=$(CDPATH='' cd "${TMPDIR:-/tmp}" && pwd -P)
work=$(mktemp -d "$tmp/makoto-payload.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd "$work"

digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    label=$1
    expected=$2
    shift 2
    rc=0
    "$derive" "$@" > out 2> diagnostic || rc=$?
    if test "$rc" != "$expected" || test -s out; then
        echo "Unexpected status or output for $label ($rc)" >&2
        cat diagnostic >&2
        exit 1
    fi
}

# The reference package used for the mutation series has an extra
# newline. Also require the exact standard file bytes to replay.
mkdir -p pkg/src changes
cat > pkg/Kamotsu.toml <<'TOML'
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
printf '%s\n' 'mod symbolic_bytes;' 'use symbolic_bytes::Word;' 'fn main() {}' '' > pkg/src/main.mkt
cat "$standard/symbolic_bytes.mkt" > pkg/src/symbolic_bytes.mkt
cat "$standard/symbolic_bytes.spec.mkt" > pkg/src/symbolic_bytes.spec.mkt
cp -R pkg changes/exact
printf '\n' >> pkg/src/symbolic_bytes.mkt
{
    cat pkg/src/main.mkt
    printf '\n#file symbolic_bytes\n'
    cat pkg/src/symbolic_bytes.mkt
    printf '\n#spec symbolic_bytes\n'
    cat pkg/src/symbolic_bytes.spec.mkt
} > input

mutate() {
    root=changes/$1
    mkdir -p "$root"
    cp -R pkg/. "$root/"
    file=src/symbolic_bytes$2.mkt
    sed "$3" "pkg/$file" > "$root/$file"
    if cmp -s "pkg/$file" "$root/$file"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
mutate enum_false .spec 's/Word::Invalid => true/Word::Invalid => false/'
mutate none_false .spec 's/None => true/None => false/'
mutate enum_bits .spec 's/admits Word::Bits(4660)/forbids Word::Bits(4660)/'
mutate enum_invalid .spec '/520,585/s/admits Word::Invalid/forbids Word::Invalid/'
mutate enum_symbol .spec '/520,521\],0,2)/s/admits Word::Symbol/forbids Word::Symbol/'
mutate option_some .spec 's/admits Some(0xff0100)/forbids Some(0xff0100)/'
mutate option_none .spec '/520,521\],0,2)/s/admits None/forbids None/'
mutate wide_store .spec '/^example store_bits(.*u128::MAX) admits true;/s/admits true/forbids true/'
mutate store_post .spec '/^pub fn store_bits(/,/^$/s/width <= 16/width <= 15/'
mutate zero_mod '' 's/left % 256/left % 0/'
mutate wide_shift '' '/^pub fn store_bits(/,/^}/s/left >> 8/left >> 128/'
mutate enum_shift '' '/^pub fn store(/,/^}/s/left >> 8/left >> 128/'
mutate store_range '' '/^pub fn store_bits(/,/^}/s/width > cells.len()-start/width > cells.len()/'
mutate store_index '' '/^pub fn store_bits(/,/^}/s/cells\[i\] =/cells[i+1] =/'
mutate word_value .spec 's/53,19\],0,2) admits Word::Bits(4660)/54,19],0,2) admits Word::Bits(4661)/'
mutate bad_owner .spec 's/Word::Bits(255)/Other::Bits(255)/'
mutate bare_field .spec 's/Word::Bits(255)/Word::Bits/'
mutate large_payload .spec 's/Word::Bits(255)/Word::Bits(18446744073709551616)/'
mutate unknown .spec 's/Word::Bits(255)/Word::Missing(255)/'
mutate bad_constructor .spec 's/admits Word::Invalid;/admits Word::Invalid(4);/'
mutate signed_payload .spec 's/Word::Bits(255)/Word::Bits(255i64)/'
mutate enum_duplicate .spec 's/Bits(u64), Symbol(u64)/Bits(u64), Bits(u64)/'
mutate changed_type .spec 's/Bits(u64)/Bits(u32)/'
mutate extra_constructor .spec 's/Symbol(u64) }/Symbol(u64), Extra }/'
mutate bad_body '' 's/Word::Bits(value)/Other::Bits(value)/'
mutate unbound '' 's/Word::Bits(value)/Word::Bits(missing)/'
mutate shadow '' 's/Bits(bits)/Bits(width)/'
mutate swap_arm '' 's/Word::Bits(bits)/Word::Symbol(bits)/;s/Word::Symbol(id)/Word::Bits(id)/'
mutate duplicate_arm '' 's/Word::Bits(bits)/Word::Symbol(bits)/'
mutate no_return '' 's/Word::Invalid => { return false; }/Word::Invalid => { }/'
mutate wrong_owner '' 's/Word::Bits(bits)/Other::Bits(bits)/'
mutate wrong_value '' 's/match value/match width/'
mutate aliased '' 's/let mut left = bits;/let mut left = bits; return false;/'
# A source edit with unchanged statements tests source bytes in the pin.
mutate annotated '' '1s/^/\/\/ Another rendering.\
/'
mkdir -p changes/labels
cp -R pkg/. changes/labels/
for ext in .mkt .spec.mkt; do
    sed -e 's/Word/Cell/g;s/Invalid/Missing/g;s/Bits/Raw/g;s/Symbol/Name/g' \
        "pkg/src/symbolic_bytes$ext" > "changes/labels/src/symbolic_bytes$ext"
done
sed -e 's/Word/Cell/g' pkg/src/main.mkt > changes/labels/src/main.mkt

# These two false bodies change the set of obligations. The independent
# witness controls below preserve all raw IDs.
for n in store_range store_index; do
    reject "$n" 3 source-payload-candidate-v1 "changes/$n"
    grep -F 'Cannot establish symbolic_bytes::store_bits#' diagnostic > /dev/null
done
for n in bad_owner bare_field large_payload unknown bad_constructor signed_payload \
    enum_duplicate changed_type extra_constructor bad_body unbound shadow swap_arm \
    duplicate_arm no_return wrong_owner wrong_value aliased; do
    reject "$n" 1 source-payload-candidate-v1 "changes/$n"
done

# Pin fields 4 through 7 are the source-log, resolved-source and ordinary
# archive digests and count. The last field pins the entire wire stream.
# The positive rows use verified method selections. Negative rows keep
# those same methods and rebind every changed goal to the S0 identity.
mkdir trials
rebind() {
    base=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$pin"; } | digest)
    awk -F'"' -v name="$n" -v base="$base" '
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
    ' "$fixtures/changed-goals" trials/pkg.wire > "$wire"
}
ok=0
refused=0
while read -r n status id log source archive count hash; do
    pkg=changes/$n
    if test "$n" = pkg; then pkg=$n; fi
    pin=trials/$n.pin
    wire=trials/$n.wire
    printf 'makoto-source-payload/1 %s %s %s %s\n' "$log" "$source" "$archive" "$count" > "$pin"
    if test "$status" = 0; then
        "$derive" source-payload-candidate-v1 "$pkg" > generated
        cmp generated "$pin"
        "$derive" issue-payload-v1 "$pkg" "$pin" > "$wire"
        test "$(digest < "$wire")" = "$hash"
        "$derive" source-payload-v1 "$pkg" "$pin" "$wire" > result
        grep -Fx '276 declared source payload proofs independently replayed.' result > /dev/null
        ok=$((ok + 1))
    else
        test "$status" = 3
        rebind
        test "$(digest < "$wire")" = "$hash"
        reject "$n" 3 source-payload-candidate-v1 "$pkg"
        grep -Fx "Cannot establish $id" diagnostic > /dev/null
        reject "$n" 3 issue-payload-v1 "$pkg" "$pin"
        grep -Fx "Cannot establish $id" diagnostic > /dev/null
        reject "$n" 1 source-payload-v1 "$pkg" "$pin" "$wire"
        grep -Fx "Cannot replay $id" diagnostic > /dev/null
        refused=$((refused + 1))
    fi
done < "$fixtures/expectations"
test "$ok" = 5
test "$refused" = 12
cp trials/pkg.pin candidate
cp trials/pkg.wire evidence
"$derive" issue-payload-v1 pkg candidate > repeated
cmp evidence repeated
test "$(grep -c '"method":1224}' evidence)" = 46
test "$(grep -c '"method":1225}' evidence)" = 3
test "$(grep -c '"method":1226}' evidence)" = 4
awk '{print "makoto-seed/1",$2}' candidate > lock

# Keep old source gates separate. Reject malformed or stale fields even
# when the statement archive itself (a comment-only edit) is unchanged.
mkdir rejected
badwire() {
    sed "$2" evidence > "rejected/$1"
    if cmp -s evidence "rejected/$1"; then exit 1; fi
    reject "$1" 1 source-payload-v1 pkg candidate "rejected/$1"
}
badpin() {
    awk -v idx="$2" '{c=substr($idx,8,1); $idx=substr($idx,1,7) (c=="0" ? "1" : "0") substr($idx,9); print}' candidate > "rejected/$1"
    if cmp -s candidate "rejected/$1"; then exit 1; fi
    reject "$1" 1 source-payload-v1 pkg "rejected/$1" evidence
}
badwire base '1s/"base":"sha256:./"base":"sha256:x/'
badwire goal '1s/"goal":"sha256:./"goal":"sha256:x/'
badwire owner '1s/symbolic_bytes/another_owner/'
badwire profile '1s/selection\/1/selection\/2/'
badwire zero '1s/"method":[0-9]*/"method":0/'
badwire leading_zero '1s/"method":/"method":0/'
badwire reserved '1s/"method":[0-9]*/"method":449/'
badwire unknown '1s/"method":[0-9]*/"method":1227/'
badwire overflow '1s/"method":[0-9]*/"method":18446744073709551616/'
badwire signed '1s/"method":/"method":-/'
badwire padding '1s/"method":/"method": /'
badwire duplicate_field '1s/"method":/"method":1,"method":/'
badwire additional_field '1s/}$/,"accepted":true}/'
badwire closed_method 's/"method":1224}/"method":1}/'
badwire guard_method 's/"method":1225}/"method":1}/'
badwire weakening_method 's/"method":1226}/"method":1}/'
badwire incorrect_reduction 's/"method":1224}/"method":1225}/'
badwire first_missing '1d'
badwire last_missing '$d'
badwire duplicate_line '1p'
{ sed -n '2p;2q' evidence; sed '2d' evidence; } > rejected/reordered
reject reordered 1 source-payload-v1 pkg candidate rejected/reordered
head -c "$(($(wc -c < evidence) - 1))" evidence > rejected/newline
reject newline 1 source-payload-v1 pkg candidate rejected/newline
{ cat evidence; printf '\n'; } > rejected/trailing
reject trailing 1 source-payload-v1 pkg candidate rejected/trailing
{ printf '\000'; cat evidence; } > rejected/nul
reject nul 1 source-payload-v1 pkg candidate rejected/nul
{ printf '%02050d\n' 0; tail -n +2 evidence; } > rejected/oversized
reject oversized 1 source-payload-v1 pkg candidate rejected/oversized
: > rejected/empty
reject empty 1 source-payload-v1 pkg candidate rejected/empty
reject absent 2 source-payload-v1 pkg candidate
reject extra 2 source-payload-v1 pkg candidate evidence ignored
reject wrong_kind 2 issue-payload-v1 pkg candidate evidence
reject extra_candidate 2 source-payload-candidate-v1 pkg candidate
badpin source_log 2
badpin resolved_source 3
badpin statements 4
sed 's/ 276$/ 275/' candidate > rejected/count
reject count 1 source-payload-v1 pkg rejected/count evidence
reject wrong_count_issue 1 issue-payload-v1 pkg rejected/count
reject missing_pin 1 issue-payload-v1 pkg rejected/empty
reject stale_pin 1 source-payload-v1 changes/annotated candidate evidence
reject stale_source_issue 1 issue-payload-v1 changes/annotated candidate
reject stale_source 1 source-payload-v1 changes/annotated trials/annotated.pin evidence
reject stale_owner 1 source-payload-v1 changes/labels trials/labels.pin evidence
reject stale_example 1 source-payload-v1 changes/word_value trials/word_value.pin evidence
reject wrong_profile 1 source-payload-v1 pkg lock evidence
reject unchanged_binary 3 source-binary-candidate-v1 pkg
grep -F 'Cannot establish symbolic_bytes::load#s18.postcondition.1' diagnostic > /dev/null
reject unchanged_inventory 1 inventory-full input
grep -F 'Cannot establish symbolic_bytes::load#s18.postcondition.1' diagnostic > /dev/null
echo 'Replayed 276 payload obligations on five packages and rejected 32 source changes, 12 rebound witnesses and 44 malformed or incompatible requests.'

# The optional third argument enables release checks. Only these two
# tools are installed in the isolated directory. The package pin and
# evidence above are independently pinned by the fixture.
if test -n "$driver"; then
    export BIN=$work/bin
    mkdir "$BIN"
    ln -s "$driver" "$BIN/makoto-package"
    ln -s "$derive" "$BIN/makoto-derive"
    "$derive" evidence-lock-v1 payload candidate > extracted
    cmp lock extracted
    "$driver" lock pkg > direct.lock
    cmp lock direct.lock
    reject crossed 1 evidence-lock-v1 binary candidate
    reject wrong_schema 1 evidence-lock-v1 payload lock
    reject missing_digest 1 evidence-lock-v1 payload rejected/empty
    sed 's/ 276$/ 0276/' candidate > rejected/padded_count
    reject padded_count 1 evidence-lock-v1 payload rejected/padded_count
    reject extra_action 2 source-payload-v1 pkg candidate evidence --build --build
    reject empty_action 2 source-payload-v1 pkg candidate evidence ''
    for action in build build-checked; do
        "$derive" source-payload-v1 pkg candidate evidence "--$action" > verified.c
        "$driver" "$action-locked" pkg lock > direct.c
        test -s verified.c
        cmp direct.c verified.c
        reject truncated 1 source-payload-v1 pkg candidate rejected/last_missing "--$action"
        reject trailing 1 source-payload-v1 pkg candidate rejected/trailing "--$action"
        reject stale 1 source-payload-v1 changes/annotated candidate evidence "--$action"
        reject invalid_method 1 source-payload-v1 pkg candidate rejected/incorrect_reduction "--$action"
        set -- --payload
        if test "$action" = build-checked; then set -- "$@" --checked; fi
        dest=bundle-$action
        sh "$here/source-release.sh" build pkg candidate "$dest" "$@"
        cmp evidence "$dest/source.proof"
        sh "$here/source-release.sh" verify pkg candidate "$dest" "$@"
        cp rejected/last_missing "$dest/source.proof"
        if sh "$here/source-release.sh" verify pkg candidate "$dest" "$@" > out 2> diagnostic; then exit 1; fi
        test ! -s out
        cp evidence "$dest/source.proof"
        printf x >> "$dest/program"
        if sh "$here/source-release.sh" verify pkg candidate "$dest" "$@" > out 2> diagnostic; then exit 1; fi
        grep -F 'Rebuilt executable differs' diagnostic > /dev/null
    done
    if sh "$here/source-release.sh" build changes/annotated candidate refused --payload > out 2> diagnostic; then exit 1; fi
    test ! -s out && test ! -e refused || exit 1
    echo 'Verified both payload translations and executable bundles and rejected stale inputs, altered receipts and changed programs.'
fi
